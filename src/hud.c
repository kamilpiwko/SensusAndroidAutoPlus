/* hud.c - the next turn on the windscreen's head-up display, and beside it in the driver display as the car's own navigation shows it there.
 *
 * Only a file inside the car's DIMManager.exe can do that: hud/helper.c, which says how. Here is all that comes before: the setting, which is
 * off as it comes; whether the car has a head-up display at all; having DIMManager load the helper, the first time that a phone guides; and
 * then what is to be seen, in the car's own numbers, in a piece of memory that both see. A car without a head-up display is only asked for
 * it, and nothing else happens.
 *
 * As with guide.c, nothing here can be tried on a PC. So a mark is kept from before the helper is loaded until something has been on the
 * displays for a few seconds (hud.try): after a run that ended in between, and after a fault in the helper or an end of DIMManager, all of
 * this is left alone until the setting is chosen anew. */
#include "unit.h"
#include "round.h"
#include "../hud/wire.h"

static volatile int hold, closing, state, bad_exit;           /* state 0: not begun, 1: the thread runs, 2: it has given up in this run */
static HANDLE share_map;
static hud_share *share;

static void marker(wchar_t *w) { wsprintfW(w, L"%shud.try", g_data); }
static void mark(int on)
{
  wchar_t w[320];
  marker(w);
  if (!on) { DeleteFileW(w); return; }
  log_flush();
  HANDLE f = CreateFileW(w, GENERIC_WRITE, 0, 0, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL | 0x80000000u, 0);      /* written through, as in guide.c */
  if (f != INVALID_HANDLE_VALUE) { DWORD put = 0; WriteFile(f, "1", 1, &put, 0); FlushFileBuffers(f); CloseHandle(f); }
}
void hud_check(void)                                   /* at the start, as guide_check */
{
  wchar_t w[320];
  marker(w);
  if (!ihu_file_exists(w)) return;
  __atomic_store_n(&hold, 1, __ATOMIC_RELEASE);
  LOGE("[hud] the last run ended badly with the head-up display: it is left alone until the setting is chosen anew");
}
void hud_dare(void) { if (__atomic_load_n(&hold, __ATOMIC_ACQUIRE)) { mark(0); __atomic_store_n(&bad_exit, 0, __ATOMIC_RELEASE); __atomic_store_n(&hold, 0, __ATOMIC_RELEASE); } }

/* ---- a turn in the car's numbers: what DIMManager's own tables make of them is an arrow of the car's. 0: there is no arrow, only words ---- */
static int hud_sign(hud_turn *t, int sign, int angle)
{
  int right = 0;
  t->symbol = 1; t->direction = t->keep_left = 0; t->link = 19; t->plot = 1; t->route = 0;
  switch (sign) {
  case AA_SIGN_STRAIGHT: break;
  case AA_SIGN_SLIGHT_LEFT: t->direction = 7; break;
  case AA_SIGN_SLIGHT_RIGHT: t->direction = 1; break;
  case AA_SIGN_LEFT: t->direction = 6; break;
  case AA_SIGN_RIGHT: t->direction = 2; break;
  case AA_SIGN_SHARP_LEFT: t->direction = 5; break;
  case AA_SIGN_SHARP_RIGHT: t->direction = 3; break;
  case AA_SIGN_U_RIGHT: right = 1; /* fall through */
  case AA_SIGN_U_LEFT: t->symbol = 2; t->keep_left = right; return 1;
  case AA_SIGN_FORK_LEFT: t->symbol = 4; t->plot = 20; t->direction = 7; break;
  case AA_SIGN_FORK_RIGHT: t->symbol = 4; t->plot = 20; t->direction = 1; break;
  case AA_SIGN_FERRY: t->symbol = 256; break;
  case AA_SIGN_THERE: t->symbol = 64; t->link = 1; break;
  case AA_SIGN_ROUND_LEFT: case AA_SIGN_ROUND_RIGHT: {
    int b = round_bearing(sign == AA_SIGN_ROUND_LEFT, angle);      /* clockwise from straight on */
    if (b < 0) return 0;
    t->symbol = 16; t->plot = 12; t->keep_left = sign == AA_SIGN_ROUND_LEFT;
    t->direction = (2 * b + 45) / 90 % 8; t->route = (b + 15) / 30 % 12;
    return 1; }
  default: return 0;                                   /* the phone does not say which: a wrong arrow is worse than none */
  }
  t->route = t->direction * 2;
  return 1;
}

/* The lanes, see AA_EV_LANES. None at all if one of them is not understood, or if there may be more than came */
static int read_lanes(hud_turn *t, const char *s)      /* 0: not lanes that the car can draw */
{
  static const u8 bit[10] = { 0, 1, 128, 2, 64, 4, 32, 8, 16, 16 };      /* of LaneShape: straight on, slight left and right, left, right, sharp left, right, back to the left, to the right */
  int n = 0, back = 0;
  if (!*s) return 0;
  for (; ; s++) {
    if (!*s || *s == ' ') {
      if (!t->open[n] || t->take[n] & (t->take[n] - 1)) return 0;      /* no arrow, or two to follow */
      n++;
      if (!*s) break;
      if (n >= HUD_LANES - 1) return 0;
      continue;
    }
    int follow = *s >= 'A', shape = follow ? *s - 'A' : *s - '0';
    if (shape < 1 || shape > 9) return 0;
    t->open[n] |= bit[shape];
    if (follow) { t->take[n] |= bit[shape]; t->best[n] = 1; }
    if (shape >= 8) back |= shape - 7;
  }
  if (back == 3) return 0;
  t->lanes_left = back == 2;
  t->lanes = n;
  return 1;
}

static void no_lanes(hud_turn *t)
{
  t->lanes = t->lanes_left = 0;
  memset(t->open, 0, sizeof t->open); memset(t->take, 0, sizeof t->take); memset(t->best, 0, sizeof t->best);
}

static void hud_lanes(hud_turn *t, const char *s)
{
  no_lanes(t);
  if (!read_lanes(t, s)) no_lanes(t);
}

static void wide(wchar_t *to, int cap, const char *s)
{
  static wchar_t w[400];
  int n = MultiByteToWideChar(65001, 0, s, -1, w, 400), i = 0;
  if (n > 0) for (; w[i] && i < cap - 1; i++) to[i] = w[i];
  for (; i < cap; i++) to[i] = 0;
}

static void turn_of(hud_turn *t, const ui_state *u)
{
  static hud_turn was;
  static u32 number;
  static char s[400];
  memset(t, 0, sizeof *t);
  t->active = g_set.hud_guidance && !__atomic_load_n(&closing, __ATOMIC_ACQUIRE) && u->stage == AA_RUNNING && u->guiding;
  if (!t->active) return;
  t->arrow = hud_sign(t, u->sign, u->exit_angle);
  if (!t->arrow) t->symbol = t->direction = t->keep_left = t->link = t->plot = t->route = 0;
  hud_lanes(t, t->arrow ? u->lanes : "");
  t->turn = number;
  const char *word = u->sign == AA_SIGN_ROUND_LEFT || u->sign == AA_SIGN_ROUND_RIGHT ? "Roundabout" : u->sign == AA_SIGN_MERGE ? "Merge" : "";
  if (word[0] && u->exit > 0) fmt(s, sizeof s, "%s, exit %d", word, u->exit); else fmt(s, sizeof s, "%s", word);
  wide(t->label, 32, s);
  wide(t->far, 32, u->distance);
  wide(t->road, 64, u->turn);
  int o = (int)strlen(s);
  fmt(s + o, (int)sizeof s - o, "%s%s%s%s", o && u->distance[0] ? " " : "", u->distance, (o || u->distance[0]) && u->turn[0] ? " " : "", u->turn);
  wide(t->line, 128, s);
  if (!number || memcmp(&t->arrow, &was.arrow, offsetof(hud_turn, label) - offsetof(hud_turn, arrow))) { number++; t->turn = number; memcpy(&was, t, sizeof was); }
}

static void tell(const hud_turn *t)
{
  static hud_turn told;
  static int have_told;
  hud_share *s = __atomic_load_n(&share, __ATOMIC_ACQUIRE);
  if (!s) return;
  if (!have_told || memcmp(&told, t, sizeof told)) {
    u32 q = __atomic_load_n(&s->seq, __ATOMIC_RELAXED);
    q = (q & 1) ? q + 2 : q + 1;
    __atomic_store_n(&s->seq, q, __ATOMIC_RELAXED);
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    memcpy(&s->turn, t, sizeof *t);
    __atomic_store_n(&s->seq, q + 1, __ATOMIC_RELEASE);
    memcpy(&told, t, sizeof told);
    have_told = 1;
  }
  u32 beat = __atomic_load_n(&s->app_beat, __ATOMIC_RELAXED) + 1;
  __atomic_store_n(&s->app_beat, beat, __ATOMIC_RELEASE);
}

/* ---- the car ---- */
static int fitted(void)                                /* what the car's settings say, as DIMManager asks them: 2, 4 and 5 are head-up displays, 0 none, or not known yet */
{
  static u32 room[64];                                 /* an APS_SystemSetting has 108 bytes */
  static void *(*make)(void *);
  static unsigned char (*ask)(void *);
  static void (*drop)(void *);
  static int looked;
  if (!looked) {
    looked = 1;
    HANDLE as = dll_load("AppSettingLib.dll");
    make = dll_function(as, "??0APS_SystemSetting@@QAA@XZ");
    ask = dll_function(as, "?GetHeadUpDisplay@APS_SharedMemoryCarConfigGetter@@QAAEXZ");
    drop = dll_function(as, "??1APS_SystemSetting@@UAA@XZ");
  }
  if (!make || !ask || !drop) return 0;
  make(room); int k = ask(room) & 0xFF; drop(room);
  return k;
}

static int alive(hud_share *s)                         /* 1: a helper runs in DIMManager */
{
  u32 b = __atomic_load_n(&s->beat, __ATOMIC_ACQUIRE);
  if (!b) return 0;
  for (int i = 0; i < 10; i++) {
    if (__atomic_load_n(&closing, __ATOMIC_ACQUIRE)) return 0;
    Sleep(200);
    if (__atomic_load_n(&s->beat, __ATOMIC_ACQUIRE) != b) return 1;
  }
  return 0;
}

static int load_it(void)
{
  static const wchar_t helper[] = L"\\Temp\\AAProdigyHud%d.dll";
  wchar_t from[320], to[64];
  DWORD n = 0, m = 0, put = 0;
  HANDLE map = CreateFileMappingW(INVALID_HANDLE_VALUE, 0, 4 /* PAGE_READWRITE */, 0, HUD_SHARE_SIZE, HUD_SHARE);
  hud_share *s = map ? MapViewOfFile(map, 6 /* read and write */, 0, 0, 0) : 0;
  if (!s) {
    if (map) CloseHandle(map);
    LOGE("[hud] no memory to share, error %u", GetLastError());
    return 0;
  }
  if (__atomic_load_n(&s->magic, __ATOMIC_ACQUIRE) == HUD_MAGIC && alive(s)) {          /* from an earlier run of the app */
    if (s->helper != HUD_HELPER) {
      LOGE("[hud] the helper of another version (%u) is in the car's DIMManager until the unit restarts: nothing is shown before that", s->helper);
      goto fail;
    }
    LOG("[hud] the helper is there already, state %u", __atomic_load_n(&s->state, __ATOMIC_ACQUIRE));
    share_map = map;
    __atomic_store_n(&share, s, __ATOMIC_RELEASE);
    return 1;
  }
  if (__atomic_load_n(&closing, __ATOMIC_ACQUIRE)) goto fail;
  u32 id = car_process_id("DIMManager.exe");
  if (!id) { LOG("[hud] the car's DIMManager is not found: nothing is shown"); goto fail; }
  HANDLE core = dll_load("coredll.dll");
  HANDLE (*load)(HANDLE, const wchar_t *) = dll_function(core, "CeLoadLibraryInProcess");
  HANDLE (*open)(DWORD, BOOL, DWORD) = dll_function(core, "OpenProcess");
  if (!load || !open) goto fail;
  /* into memory: a file on the disk that DIMManager holds would be in the way of the app's next update */
  wsprintfW(from, L"%sAAProdigyHud.dll", g_app);
  wsprintfW(to, helper, HUD_HELPER);
  u8 *a = ihu_read_file(from, &n), *b = ihu_file_exists(to) ? ihu_read_file(to, &m) : 0;
  int there = a && b && n == m && !memcmp(a, b, n);
  if (a && !there) {
    HANDLE f = CreateFileW(to, GENERIC_WRITE, 0, 0, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, 0);
    if (f != INVALID_HANDLE_VALUE) { there = WriteFile(f, a, n, &put, 0) && put == n; CloseHandle(f); }
  }
  if (a) ihu_free(a);
  if (b) ihu_free(b);
  if (!there) { LOGE("[hud] the helper cannot be put into \\Temp, error %u", GetLastError()); goto fail; }
  if (__atomic_load_n(&closing, __ATOMIC_ACQUIRE)) goto fail;
  memset(s, 0, sizeof *s);
  s->helper = HUD_HELPER;
  __atomic_store_n(&s->magic, HUD_MAGIC, __ATOMIC_RELEASE);
  HANDLE process = open(0x1F0FFF /* PROCESS_ALL_ACCESS */, 0, id);
  if (!process) { LOGE("[hud] DIMManager cannot be opened, error %u", GetLastError()); goto fail; }
  LOG("[hud] DIMManager (%x) is asked to load the helper", id);
  mark(1);
  HANDLE module = load(process, to);
  DWORD e = GetLastError();
  CloseHandle(process);
  if (!module) { LOGE("[hud] DIMManager does not load it, error %u", e); mark(0); goto fail; }
  share_map = map;
  __atomic_store_n(&share, s, __ATOMIC_RELEASE);
  return 1;
fail:
  UnmapViewOfFile(s);
  CloseHandle(map);
  return 0;
}

static void leave(int badly)                           /* badly: not again before the setting is chosen anew */
{
  static hud_turn none;
  if (badly) __atomic_store_n(&bad_exit, 1, __ATOMIC_RELEASE);
  if (__atomic_load_n(&share, __ATOMIC_ACQUIRE)) tell(&none);
  mark(badly);
  if (badly) __atomic_store_n(&hold, 1, __ATOMIC_RELEASE);
  __atomic_store_n(&state, 2, __ATOMIC_RELEASE);
}

static DWORD hud_thread(void *unused)
{
  static const char *const whys[] = { "?", "that is another DIMManager than the two that were read", "its code is not what was read", "the car's libraries are not all there", "a fault could not be caught", "its objects are not as they were read", "its events do not come through" };
  static ui_state u;
  static hud_turn t;
  int kind = -1, loaded = 0, mark_cleared = 0;
  u32 before = 0, beat = 0, still = 0, since = 0, shown = 0, good = 0, checks = 0;
  (void)unused;
  for (u32 i = 0; ; i++, Sleep(200)) {
    session_ui(&u);
    if (!loaded) {
      if (__atomic_load_n(&closing, __ATOMIC_ACQUIRE)) { __atomic_store_n(&state, 2, __ATOMIC_RELEASE); return 0; }
      if (!g_set.hud_guidance || u.stage != AA_RUNNING || !u.guiding || i % (checks < 15 ? 10 : 150)) continue;
      checks++;
      int k = fitted();
      if (k != kind) { kind = k; LOG("[hud] the car says head-up display %d%s", k, k == 2 || k == 4 || k == 5 ? "" : ": it has none, and nothing is touched"); }
      if (k != 2 && k != 4 && k != 5) continue;
      if (__atomic_load_n(&closing, __ATOMIC_ACQUIRE)) { __atomic_store_n(&state, 2, __ATOMIC_RELEASE); return 0; }
      if (!load_it()) {
        if (__atomic_load_n(&closing, __ATOMIC_ACQUIRE)) __atomic_store_n(&state, 2, __ATOMIC_RELEASE);
        else leave(0);
        return 0;
      }
      loaded = 1; since = GetTickCount(); beat = __atomic_load_n(&share->beat, __ATOMIC_ACQUIRE);
    }
    hud_share *sh = __atomic_load_n(&share, __ATOMIC_ACQUIRE);
    turn_of(&t, &u);
    tell(&t);
    u32 s = __atomic_load_n(&sh->state, __ATOMIC_ACQUIRE), now = GetTickCount();
    if (s != before) {
      before = s;
      if (s == HUD_READY) LOG("[hud] the helper works, on DIMManager's own thread");
    }
    if (s == HUD_REFUSED) {
      u32 why = __atomic_load_n(&sh->why, __ATOMIC_RELAXED);
      LOG("[hud] the helper leaves it alone: %s", whys[why < sizeof whys / sizeof *whys ? why : 0]);
      leave(0);
      return 0;
    }
    if (s == HUD_FAULT) {
      u32 fault = __atomic_load_n(&sh->fault, __ATOMIC_ACQUIRE);
      u32 fault_at = __atomic_load_n(&sh->fault_at, __ATOMIC_RELAXED);
      LOGE("[hud] a fault in the helper, caught: %x at %x. It does nothing more", fault, fault_at);
      leave(1);
      return 0;
    }
    u32 b = __atomic_load_n(&sh->beat, __ATOMIC_ACQUIRE);
    if (b != beat) { beat = b; still = 0; }
    else if (++still >= 50) { LOGE("[hud] nothing is heard of the helper for 10 s: DIMManager has ended or hangs"); leave(1); return 0; }
    if (s < HUD_READY && now - since > 30000) { LOG("[hud] DIMManager was not ready for it in 30 s"); leave(0); return 0; }
    u32 shn = __atomic_load_n(&sh->shown, __ATOMIC_ACQUIRE);
    if (shn != shown) { shown = shn; LOG("[hud] on the displays: %s (kind %u, driver display %u, %u signs drawn)", shown == 2 ? "the turn with its arrow" : shown ? "the turn in words" : "nothing of ours", sh->hud, sh->dim, sh->pictures); }
    if (shown && !good && !mark_cleared) good = now ? now : 1;
    if (good && !mark_cleared && now - good > 5000) { mark_cleared = 1; mark(0); }      /* it has been there for a while, and all goes on */
  }
}

void hud_start(void)                                   /* only if the setting asks for it */
{
  int none = 0;
  if (!g_set.hud_guidance || __atomic_load_n(&hold, __ATOMIC_ACQUIRE)) return;
  if (!__atomic_compare_exchange_n(&state, &none, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return;
  if (!thread_start("head-up display", hud_thread, 0, 0, 252)) __atomic_store_n(&state, 0, __ATOMIC_RELEASE);
}

void hud_end(void)                                     /* the app closes: what is shown is taken away. Without this the helper does it by itself after three seconds */
{
  __atomic_store_n(&closing, 1, __ATOMIC_RELEASE);
  if (__atomic_load_n(&state, __ATOMIC_ACQUIRE) != 1) return;
  hud_share *s0 = __atomic_load_n(&share, __ATOMIC_ACQUIRE);
  u32 b0 = s0 && __atomic_load_n(&s0->magic, __ATOMIC_ACQUIRE) == HUD_MAGIC ? __atomic_load_n(&s0->beat, __ATOMIC_ACQUIRE) : 0;
  for (int i = 0; i < 10 && __atomic_load_n(&state, __ATOMIC_ACQUIRE) == 1 && !__atomic_load_n(&bad_exit, __ATOMIC_ACQUIRE); i++) {
    hud_share *s = __atomic_load_n(&share, __ATOMIC_ACQUIRE);
    if (s && __atomic_load_n(&s->magic, __ATOMIC_ACQUIRE) == HUD_MAGIC &&
        !__atomic_load_n(&s->shown, __ATOMIC_ACQUIRE) &&
        b0 && __atomic_load_n(&s->beat, __ATOMIC_ACQUIRE) != b0) break;
    Sleep(100);
  }
  hud_share *s = __atomic_load_n(&share, __ATOMIC_ACQUIRE);
  if (s && __atomic_load_n(&s->magic, __ATOMIC_ACQUIRE) == HUD_MAGIC &&
      !__atomic_load_n(&bad_exit, __ATOMIC_ACQUIRE) &&
      b0 && __atomic_load_n(&s->beat, __ATOMIC_ACQUIRE) != b0 &&
      __atomic_load_n(&s->state, __ATOMIC_ACQUIRE) == HUD_READY &&
      !__atomic_load_n(&s->fault, __ATOMIC_ACQUIRE) &&
      !__atomic_load_n(&s->shown, __ATOMIC_ACQUIRE))
    mark(0);                                           /* closed in the first seconds: that is no crash */
}
