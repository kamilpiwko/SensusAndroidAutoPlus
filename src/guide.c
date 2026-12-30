/* guide.c - the car's own source for spoken directions, asked for as the car's Android Auto asks for it.
 *
 * The car plays a spoken direction on a channel of its own, with a volume of its own: the dial sets that one while somebody speaks, and
 * the music's otherwise. A program gets that channel from the car's HMI manager, one prompt at a time: "information source 21, Android
 * Auto guidance, for application 38". Asked with IPILib.dll, the library the car's programs talk to each other with; the answer comes as
 * an event. Then the samples go to the wave device "RG Output" (sound.c). All of it as another Android Auto for these units does it,
 * which has run in cars: there it was found that the second output of QtVictoriaIF, which sound.c asks for while the radio plays, is
 * granted and then heard nowhere.
 *
 * IPILib needs an end of its own in the program first: an IPI_ExternalInterface, an event handler that it is hung on, and a thread for
 * each. Their objects are made in memory of ours, so the library has to be the one that was read: every function is looked for where it
 * lies in the IPILib of an IHU 3.2, and anything else is left alone (an IHU 3.0 has another, so there is none of this). Nothing here can
 * be tried on a PC. So it is a setting that is off as it comes, a mark is kept while it starts (guide.try): a run that ended there is
 * not followed by another try, until the setting is chosen anew. Whatever does not work: the prompt is mixed into the music, as ever. */
#include "unit.h"

enum { APP_ANDROID_AUTO = 38, KIND_GUIDANCE = 21, REFUSED_FOR = 30000 };
typedef void *(*instance)(void);
typedef void *(*ctor_int)(void *, int);
typedef void *(*ctor_ints)(void *, int, int);
typedef void (*method)(void *);
typedef void (*attach_fn)(void *, void *);
typedef int (*query)(void *);
typedef int (*with_mute_fn)(long, unsigned char, unsigned short, unsigned short, unsigned char);
typedef int (*status_fn)(long, unsigned char, unsigned short, unsigned short);

#define GUARD 0x5AFE0B1Du
typedef struct { u32 body[256], guard[4]; } ipi_obj;
typedef struct { u32 body[16], guard[4]; } recv_obj;
typedef struct { void *base, *first; u32 first_protect, size, state, protect, type; } region;
static ipi_obj iface_obj, dispatcher_obj;              /* the library's objects, in memory of ours: never given back */
static recv_obj receiver_obj;
static u32 receiver_calls[128];
#define iface (iface_obj.body)
#define dispatcher (dispatcher_obj.body)
#define receiver (receiver_obj.body)
static method loop, event_loop, quit, stop;
static ctor_int event_ctor;
static instance owner;
static query connected;
static void *nav;
static void **receiver_slot;
static with_mute_fn with_mute;
static status_fn status;
static HANDLE rx, dispatch, made, start_th;
static volatile int state, reply, hold, closing, dispatcher_ready, dispatch_cancel, active;     /* state 0: not begun, 1: starting, 2: ready, 3: it does not work, 4: closed. reply 1: permitted, 2: denied */
static int dispatch_waited_ok;
static volatile int held;                              /* the source is asked for or ours */
static u32 refused_at;

static void set_failed(void)
{
  int cur = __atomic_load_n(&state, __ATOMIC_ACQUIRE);
  while (cur != 4 && cur != 3) {
    if (__atomic_compare_exchange_n(&state, &cur, 3, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return;
  }
}

static void fresh_ipi(ipi_obj *o) { memset(o, 0, sizeof *o); for (int i = 0; i < 4; i++) o->guard[i] = GUARD; }
static int whole_ipi(const ipi_obj *o) { for (int i = 0; i < 4; i++) if (o->guard[i] != GUARD) return 0; return 1; }
static void fresh_recv(recv_obj *o) { memset(o, 0, sizeof *o); for (int i = 0; i < 4; i++) o->guard[i] = GUARD; }
static int whole_recv(const recv_obj *o) { for (int i = 0; i < 4; i++) if (o->guard[i] != GUARD) return 0; return 1; }

static void marker(wchar_t *w) { wsprintfW(w, L"%sguide.try", g_data); }
static void mark(int on)
{
  wchar_t w[320];
  marker(w);
  if (!on) { DeleteFileW(w); return; }
  log_flush();
  HANDLE f = CreateFileW(w, 0x40000000, 0, 0, 2, 0x80 | 0x80000000u, 0);      /* written through: the mark must be there if the unit dies in the next moment */
  if (f != (HANDLE)-1) { DWORD put = 0; WriteFile(f, "1", 1, &put, 0); FlushFileBuffers(f); CloseHandle(f); }
}
void guide_check(void)                                 /* at the start, as plane_check */
{
  wchar_t w[320];
  marker(w);
  if (!ihu_file_exists(w)) return;
  __atomic_store_n(&hold, 1, __ATOMIC_RELEASE);
  LOGE("[guide] the last run ended while the car's source for directions was starting: it is left alone until the setting is chosen anew");
}
void guide_dare(void) { if (__atomic_load_n(&hold, __ATOMIC_ACQUIRE)) { mark(0); __atomic_store_n(&hold, 0, __ATOMIC_RELEASE); } }
int guide_held(void) { return __atomic_load_n(&hold, __ATOMIC_ACQUIRE); }

/* the car's answer, on the library's thread: an event with the state at +28 (0: permitted) and the kind of source at +36 */
static void on_sound_out(void *self, const u8 *event)
{
  (void)self;
  if (!event) return;
  u32 stat = event[28], kind = (u32)event[36] | (u32)event[37] << 8;
  LOGD("[guide] the car: source %u is %s (%u)", kind, stat ? "refused" : "ours", stat);
  if (kind == KIND_GUIDANCE) __atomic_store_n(&reply, stat ? 2 : 1, __ATOMIC_RELEASE);
}

static DWORD events(void *unused)                      /* the event handler is made on the thread that it runs on */
{
  (void)unused;
  fresh_ipi(&dispatcher_obj);
  event_ctor(dispatcher, 0);
  if (!whole_ipi(&dispatcher_obj) || dispatcher[116]) {
    int s = 1;
    __atomic_compare_exchange_n(&state, &s, 3, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    SetEvent(made);
    return 0;
  }
  __atomic_store_n(&dispatcher_ready, 1, __ATOMIC_SEQ_CST);
  SetEvent(made);
  if (__atomic_load_n(&dispatch_cancel, __ATOMIC_SEQ_CST)) return 0;
  event_loop(dispatcher);
  set_failed();
  return 0;
}
static DWORD receive(void *unused)
{
  (void)unused;
  loop(iface);
  set_failed();
  return 0;
}

static void teardown(void)
{
  guide_give_back();
  int rx_stopped = 1, dispatch_stopped = 1;
  if (rx) { if (quit) quit(iface); rx_stopped = (WaitForSingleObject(rx, 1000) == 0); CloseHandle(rx); rx = 0; }
  __atomic_store_n(&dispatch_cancel, 1, __ATOMIC_SEQ_CST);
  if (dispatch) {
    if (__atomic_load_n(&dispatcher_ready, __ATOMIC_SEQ_CST)) {
      if (stop) stop(dispatcher);
      DWORD dw = WaitForSingleObject(dispatch, 1000);
      dispatch_stopped = (dw == 0);
      CloseHandle(dispatch);
      dispatch = 0;
      if (made && (dispatch_waited_ok || dw == 0)) { CloseHandle(made); made = 0; }
    } else if (dispatch_waited_ok) {
      dispatch_stopped = (WaitForSingleObject(dispatch, 1000) == 0);
      CloseHandle(dispatch);
      dispatch = 0;
      if (made) { CloseHandle(made); made = 0; }
    } else dispatch_stopped = 0;
  } else if (made) { CloseHandle(made); made = 0; }
  if (rx_stopped && dispatch_stopped && receiver_slot && *receiver_slot == (void *)receiver) { *receiver_slot = 0; receiver_slot = 0; }
}

static int begin(void)
{
  HANDLE ipi = dll_load("\\Windows\\IPILib.dll"), ne = dll_load("\\Windows\\NEventBaseLib.dll");
  HANDLE core = dll_load("coredll.dll");
  DWORD (*vquery)(const void *, region *, DWORD) = dll_function(core, "VirtualQuery");
  if (!ipi || !ne || !vquery) { LOG("[guide] the car's library for it is not there"); return 0; }
  owner = dll_function(ipi, "?GetInstance@IPI_ExternalInterface@@KAPAV1@XZ");
  ctor_ints ctor = dll_function(ipi, "??0IPI_ExternalInterface@@QAA@HH@Z");
  method init = dll_function(ipi, "?Initialize@IPI_ExternalInterface@@UAAXXZ");
  attach_fn attach = dll_function(ipi, "?NotifyEventHandler@IPI_ExternalInterface@@UAAXPAVNEventHandler@@@Z");
  loop = dll_function(ipi, "?MsgWaitLoop@IPI_ExternalInterface@@MAAXXZ");
  quit = dll_function(ipi, "?QuitWait@IPI_ExternalInterface@@UAAXXZ");
  instance nav_instance = dll_function(ipi, "?GetInstance@IPI_Navi@@CAPAV1@XZ");
  query connect = dll_function(ipi, "?ConnectProc@IPI_Core@@MAA?AW4IPI_RESULT@@XZ");
  connected = dll_function(ipi, "?IsConnected@IPI_Core@@MAAHXZ");
  with_mute = dll_function(ipi, "?GetSoundOutStatusWithMute@IPI_HMIManager@@SA?AW4IPI_RESULT@@JEGGE@Z");
  status = dll_function(ipi, "?GetSoundOutStatus@IPI_HMIManager@@SA?AW4IPI_RESULT@@JEGG@Z");
  method receiver_ctor = dll_function(ipi, "??0IPI_HMIReplyEventReceiver@@QAA@XZ");
  void **receiver_now = dll_function(ipi, "?receiver@IPI_HMIReplyEvent@@0PAVIPI_HMIReplyEventReceiver@@A");
  event_ctor = dll_function(ne, "??0NEventHandler@@QAA@H@Z");
  event_loop = dll_function(ne, "?EventWaitLoop@NEventHandler@@QAAXXZ");
  stop = dll_function(ne, "?Stop@NEventHandler@@QAAXXZ");
  size_t o = (size_t)owner;
  if (!owner || !ctor || !init || !attach || !loop || !quit || !nav_instance || !connect || !connected || !with_mute || !status || !receiver_ctor || !receiver_now || !event_ctor || !event_loop || !stop ||
      (size_t)ctor - o != 0x32FE8 || (size_t)init - o != 0x31678 || (size_t)attach - o != 0x316FC || (size_t)loop - o != 0x31AB4 || (size_t)quit - o != 0x31A10 || (size_t)nav_instance - o != 0x62958 ||
      (size_t)connect - o != 0x327F4 || (size_t)connected - o != 0x32854 || (size_t)event_loop - (size_t)event_ctor != 0xED4 || (size_t)event_ctor - (size_t)stop != 0x3B4) {
    LOG("[guide] the car's library is another than the one that was read (an IHU 3.2's): nothing of it is touched");
    return 0;
  }
  if (__atomic_load_n(&closing, __ATOMIC_ACQUIRE)) return 0;
  if (owner()) { LOG("[guide] the program has an end in the car's library already: it is not replaced"); return 0; }
  if (*receiver_now) { LOG("[guide] somebody in the program hears the HMI manager's answers already: left alone"); return 0; }
  mark(1);                                             /* from here on memory of ours is the library's */
  made = CreateEventW(0, 1, 0, 0);
  dispatch = made ? thread_start("guide events", events, 0, 65536, 251) : 0;
  DWORD waited = dispatch ? WaitForSingleObject(made, 5000) : 1;
  dispatch_waited_ok = dispatch && waited == 0;
  if (!dispatch || waited != 0 || __atomic_load_n(&state, __ATOMIC_ACQUIRE) == 3 || !__atomic_load_n(&dispatcher_ready, __ATOMIC_ACQUIRE)) {
    LOGE("[guide] the event handler does not start");
    goto fail;
  }
  if (__atomic_load_n(&closing, __ATOMIC_ACQUIRE)) goto fail;
  fresh_ipi(&iface_obj);
  ctor(iface, 8192, 8192);
  if (!whole_ipi(&iface_obj)) { LOGE("[guide] the end object is larger than expected"); goto fail; }
  attach(iface, dispatcher); init(iface);
  if (!whole_ipi(&iface_obj) || owner() != (void *)iface || !iface[33] || iface[32] != 8192) {
    LOGE("[guide] the end in the car's library is not as it was read: %x %x", iface[32], iface[33]);
    goto fail;
  }
  if (!(nav = nav_instance())) { LOGE("[guide] no way to the car's programs"); goto fail; }
  int r = connect(nav), is = connected(nav);
  LOG("[guide] connected to the car's programs: %d, %d", r, is);
  if (is != 1 || __atomic_load_n(&closing, __ATOMIC_ACQUIRE)) goto fail;
  if (!(rx = thread_start("guide answers", receive, 0, 65536, 251))) goto fail;
  if (__atomic_load_n(&closing, __ATOMIC_ACQUIRE)) goto fail;
  fresh_recv(&receiver_obj);
  receiver_ctor(receiver);
  if (*receiver_now == (void *)receiver) receiver_slot = receiver_now;
  if (!whole_recv(&receiver_obj)) { LOGE("[guide] the reply receiver is larger than expected"); goto fail; }
  u32 vt = receiver[0];
  region m;
  memset(&m, 0, sizeof m);
  if (!vt || (vt & 3) || vquery((const void *)(size_t)vt, &m, sizeof m) < sizeof m ||
      m.state != 0x1000u || (m.protect & 0x101u) || !(m.protect & 0xEEu) ||
      vt < (u32)(size_t)m.base || vt - (u32)(size_t)m.base >= m.size) {
    LOGE("[guide] the reply receiver table cannot be read");
    goto fail;
  }
  u32 avail = m.size - (vt - (u32)(size_t)m.base);
  if (avail < 12) { LOGE("[guide] the reply receiver table is too short: %u", avail); goto fail; }
  u32 copy_n = avail < (u32)sizeof receiver_calls ? (avail & ~3u) : (u32)sizeof receiver_calls;
  if (__atomic_load_n(&closing, __ATOMIC_ACQUIRE)) goto fail;
  memset(receiver_calls, 0, sizeof receiver_calls);
  memcpy(receiver_calls, (const void *)(size_t)vt, copy_n);
  receiver_calls[2] = (u32)(size_t)on_sound_out;       /* its third call: the state of a sound source */
  __atomic_store_n(&receiver[0], (u32)(size_t)receiver_calls, __ATOMIC_RELEASE);
  if (*receiver_now != (void *)receiver) { LOGE("[guide] the HMI manager's answers do not come to us"); goto fail; }
  return 1;
fail:
  teardown();
  return 0;
}

static DWORD starting(void *unused)
{
  (void)unused;
  int ok = begin();
  mark(0);
  if (ok) __atomic_store_n(&active, 1, __ATOMIC_RELEASE);
  int s = 1;
  int won = __atomic_compare_exchange_n(&state, &s, ok ? 2 : 3, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
  if (ok && !won && __atomic_exchange_n(&active, 0, __ATOMIC_ACQ_REL)) teardown();     /* state left 1 while begin() ran: we own teardown */
  int cur = __atomic_load_n(&state, __ATOMIC_ACQUIRE);
  LOG("[guide] the car's own source for directions %s", cur == 2 ? "can be asked for" : "is not used: prompts are mixed into the music");
  return 0;
}

void guide_start(void)                                 /* once, and only if the setting asks for it */
{
  int none = 0;
  if (!g_set.guidance_source || __atomic_load_n(&hold, __ATOMIC_ACQUIRE) || old_unit() || __atomic_load_n(&closing, __ATOMIC_ACQUIRE)) return;
  if (!__atomic_compare_exchange_n(&state, &none, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return;
  HANDLE th = thread_start("guide start", starting, 0, 65536, 251);
  if (!th) { __atomic_store_n(&state, 3, __ATOMIC_RELEASE); return; }
  __atomic_store_n(&start_th, th, __ATOMIC_RELEASE);
}

int guide_ready(void) { return g_set.guidance_source && !__atomic_load_n(&closing, __ATOMIC_ACQUIRE) && __atomic_load_n(&state, __ATOMIC_ACQUIRE) == 2 && owner() == (void *)iface && connected(nav) == 1; }

/* 1: asked, the answer comes to guide_reply. After a refusal (a call has the sound, say) it is not asked again for half a minute: asking,
 * being refused and giving back several times a second left a car without the sound of a call, as that other program found */
int guide_ask(void)
{
  if (!guide_ready()) return 0;
  if (refused_at && (int)(GetTickCount() - refused_at) < (int)REFUSED_FOR) return 0;      /* signed: the time is made odd, so it can lie a millisecond ahead */
  refused_at = 0;
  __atomic_store_n(&reply, 0, __ATOMIC_RELEASE);
  int r = with_mute(APP_ANDROID_AUTO, 1, 0, KIND_GUIDANCE, 0);
  LOGD("[guide] asked the car for its source for directions: %d (0 is good)", r);
  __atomic_store_n(&held, r == 0, __ATOMIC_RELEASE);
  return r == 0;
}
int guide_reply(void) { return __atomic_load_n(&reply, __ATOMIC_ACQUIRE); }
void guide_refused(void) { u32 rt = GetTickCount(); refused_at = rt ? rt : 1; }
void guide_give_back(void)
{
  if (!__atomic_exchange_n(&held, 0, __ATOMIC_ACQ_REL)) return;
  LOGD("[guide] the source for directions is given back: %d", status(APP_ANDROID_AUTO, 0, 0, KIND_GUIDANCE));
}

void guide_end(void)                                   /* the app closes */
{
  __atomic_store_n(&closing, 1, __ATOMIC_RELEASE);
  HANDLE th = __atomic_exchange_n(&start_th, 0, __ATOMIC_ACQ_REL);
  if (th) { WaitForSingleObject(th, 1500); CloseHandle(th); }
  __atomic_exchange_n(&state, 4, __ATOMIC_ACQ_REL);
  if (__atomic_exchange_n(&active, 0, __ATOMIC_ACQ_REL)) teardown();
}
