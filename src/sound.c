/* sound.c - the phone's three sounds, mixed and played.
 *
 * The car gives its sound to one app at a time. As music ("entertainment") we ask for it only when the phone wants to play, and stop
 * at once when the car takes it back. For a spoken direction while the radio plays, the unit has a second, "infotainment", output;
 * whether it gives that to an app like this one is not known, so it is tried, and written down. All of it happens on one thread. */
#include "unit.h"
#include "aac.h"

typedef struct { WORD tag, channels; DWORD rate, bytes_per_second; WORD block, bits, extra; } wave_format;
typedef struct wave_header { char *data; DWORD length, recorded, user, flags, loops; struct wave_header *next; DWORD reserved; } wave_header;
#define DONE 1
#define FRAMES 480
#define BUFFERS 6                                      /* 60 ms in all */
static short samples[BUFFERS][FRAMES * 2];
static wave_header header[BUFFERS];
volatile int sound_ours;

/* ---- what has come from the phone ---- */
#define RING 262144u                                   /* samples; a power of two */
typedef struct { short s[RING]; volatile u32 in, out; u32 pos, lost, gaps, dry, holes, hole_ms; int playing; volatile int on; volatile u32 last; } ring;     /* dry: since when there is nothing to play. holes: it went on soon after */
static ring rings[AA_STREAMS];
static const int channels[AA_STREAMS] = { 2, 1, 1 };
static const u32 rates[AA_STREAMS] = { 48000, 16000, 16000 };
static const char *const names[AA_STREAMS] = { "music", "directions", "voice" };
static lock lk, aac_lk, qvi_lk, focus_lk;
static HANDLE wake, voice_wake;
static void voice_wait(DWORD ms) { if (voice_wake) WaitForSingleObject(voice_wake, ms); else Sleep(ms); }
static volatile int ready, owner_ready;
static inline u32 ring_in(const ring *r) { return __atomic_load_n(&r->in, __ATOMIC_ACQUIRE); }
static inline void ring_set_out(ring *r, u32 v) { __atomic_store_n(&r->out, v, __ATOMIC_RELEASE); }

/* Kept in hand before a stream starts: so much, or less if no more has come for `quiet`. Through the air it comes in gusts, and a hole is worse than a delay. */
static const struct { u32 hand, speech_hand, quiet, speech_quiet, most, left; } ways[2] = { { 80, 80, 60, 60, 1500, 300 }, { 600, 200, 700, 250, 2000, 800 } };
static volatile int way;
void sound_way(int wireless) { way = wireless != 0; }

void sound_data(int stream, const u8 *p, u32 n)
{
  if (stream < 0 || stream >= AA_STREAMS || !__atomic_load_n(&ready, __ATOMIC_ACQUIRE)) return;
  ring *r = &rings[stream];
  n /= 2;
  if (channels[stream] == 2) n &= ~1u;
  if (!n) return;
  lock_in(&lk);
  u32 in = r->in, out = __atomic_load_n(&r->out, __ATOMIC_ACQUIRE);
  if (n > RING - (in - out)) { if (r->lost++ < 10) LOGE("[sound] %s: %u samples do not fit and are dropped", names[stream], n); }
  else {
    __atomic_store_n(&r->last, GetTickCount(), __ATOMIC_RELEASE); /* before the samples can be seen */
    for (u32 i = 0; i < n; i++) r->s[(in + i) % RING] = (short)(p[2 * i] | p[2 * i + 1] << 8);
    __atomic_store_n(&r->in, in + n, __ATOMIC_RELEASE);
  }
  lock_out(&lk);
  if (wake) SetEvent(wake);
  if ((stream == AA_GUIDANCE || stream == AA_SPEECH) && voice_wake) SetEvent(voice_wake);
}

/* ---- the music as AAC: copied under aac_lk off session.lk, decoded on sound_thread ---- */
#define AAC_RING 131072u
static u8 aac_buf[AAC_RING];
static u32 aac_in, aac_rd, aac_dropped;
static volatile u32 aac_epoch;
static int aac_stop_req, aac_tell_req, aac_reset_req;
static volatile int quiet;
static u32 waiting(int s);
static aac *dec;
static u32 aac_came, aac_frames, aac_broken, aac_useless, aac_ms;
static void aac_out(void *c, const short *pairs, int frames) { (void)c; aac_frames++; sound_data(AA_MEDIA, (const u8 *)pairs, (u32)frames * 4); }
static void aac_tell(const char *when) { if (aac_frames) LOG("[sound] AAC%s: %u kB made into %u s of music in %u ms, %u of %u frames broken", when, aac_came >> 10, aac_frames * 64 / 3000, aac_ms, aac_broken, aac_frames); }
void sound_aac(const u8 *p, u32 n)
{
  if (!n || !__atomic_load_n(&ready, __ATOMIC_ACQUIRE)) return;
  u32 drop = 0;
  lock_in(&aac_lk);
  u32 avail = aac_in - aac_rd;
  if (n > AAC_RING - avail) drop = ++aac_dropped;
  else {
    u32 pos = aac_in & (AAC_RING - 1), first = AAC_RING - pos;
    if (first > n) first = n;
    memcpy(aac_buf + pos, p, first);
    if (n > first) memcpy(aac_buf, p + first, n - first);
    aac_in += n;
  }
  lock_out(&aac_lk);
  if (drop && drop <= 10) LOGE("[sound] AAC: %u bytes do not fit and are dropped", n);
  if (wake) SetEvent(wake);
}

static void aac_discard(void)
{
  int do_reset = 0, do_stop = 0;
  lock_in(&aac_lk);
  if (aac_reset_req) {
    do_reset = 1; do_stop = aac_tell_req;
    aac_reset_req = aac_tell_req = aac_stop_req = 0; aac_dropped = 0;
  } else if (aac_stop_req) {
    do_stop = 1; aac_stop_req = 0;
  }
  if (aac_rd != aac_in) do_reset = 1;
  aac_rd = aac_in;
  lock_out(&aac_lk);
  if (do_stop) aac_tell(" so far");
  if (do_reset && dec) aac_reset(dec);
  if (do_stop || do_reset) aac_came = aac_frames = aac_broken = aac_useless = aac_ms = 0;
}

static void aac_drain(u32 limit)
{
  static u8 chunk[4096];
  u32 done = 0;
  for (;;) {
    if (__atomic_load_n(&quiet, __ATOMIC_ACQUIRE)) break;
    int do_reset = 0, do_stop = 0;
    u32 n = 0, ep = 0;
    lock_in(&aac_lk);
    if (aac_reset_req) {
      do_reset = 1; do_stop = aac_tell_req;
      aac_reset_req = aac_tell_req = 0; aac_dropped = 0;
    } else {
      u32 avail = aac_in - aac_rd;
      int pcm_full = waiting(AA_MEDIA) > rates[AA_MEDIA] / 1000 * ways[way].most && avail < AAC_RING - 16384;
      if (avail > 0 && !pcm_full && (!limit || done < limit)) {
        n = avail;
        if (n > sizeof chunk) n = sizeof chunk;
        if (limit && n > limit - done) n = limit - done;
        u32 pos = aac_rd & (AAC_RING - 1), first = AAC_RING - pos;
        if (first > n) first = n;
        memcpy(chunk, aac_buf + pos, first);
        if (n > first) memcpy(chunk + first, aac_buf, n - first);
        aac_rd += n;
        ep = __atomic_load_n(&aac_epoch, __ATOMIC_ACQUIRE);
      } else if (avail == 0 && aac_stop_req) {
        do_stop = 1; aac_stop_req = 0;
      }
    }
    lock_out(&aac_lk);
    if (do_reset) {
      if (do_stop) aac_tell(" so far");
      if (dec) aac_reset(dec);
      aac_came = aac_frames = aac_broken = aac_useless = aac_ms = 0;
      continue;
    }
    if (!n) {
      if (do_stop) { aac_tell(" so far"); aac_came = aac_frames = aac_broken = aac_useless = aac_ms = 0; }
      break;
    }
    u32 t = GetTickCount(), before = aac_frames;
    if (!dec) {
      if (!(dec = ihu_alloc(aac_size()))) {
        if (ep == __atomic_load_n(&aac_epoch, __ATOMIC_ACQUIRE) && !__atomic_load_n(&quiet, __ATOMIC_ACQUIRE))
          session_plain_sound("no memory for the AAC decoder");
        lock_in(&aac_lk); aac_rd = aac_in; lock_out(&aac_lk);
        return;
      }
      aac_init(dec);
      LOG("[sound] the AAC decoder is set up, %u ms", GetTickCount() - t);
    }
    int bad = aac_push(dec, chunk, n, aac_out, 0);
    aac_came += n;
    if (bad && aac_broken < 5) LOGE("[sound] AAC: %d frame(s) broken: %s", bad, aac_trouble(dec));
    aac_broken += (u32)bad;
    if (aac_frames - before > (u32)bad) aac_useless = 0;
    else if ((aac_useless += n) > 65536) {
      aac_useless = 0;
      if (ep == __atomic_load_n(&aac_epoch, __ATOMIC_ACQUIRE) && !__atomic_load_n(&quiet, __ATOMIC_ACQUIRE))
        session_plain_sound("the phone's AAC cannot be read");
    }
    aac_ms += GetTickCount() - t;
    if (before / 3000 != aac_frames / 3000) aac_tell("");     /* about once a minute */
    done += n;
  }
}

void sound_stream(int stream, int on)
{
  if (stream < 0 || stream >= AA_STREAMS) return;
  if (stream == AA_MEDIA) {
    lock_in(&aac_lk);
    if (!on) aac_stop_req = 1;
    else {
      __atomic_fetch_add(&aac_epoch, 1, __ATOMIC_RELEASE);
      if (aac_stop_req) { aac_tell_req = 1; aac_stop_req = 0; }
      aac_rd = aac_in; aac_reset_req = 1;
    }
    lock_out(&aac_lk);
  }
  LOG("[sound] %s %s", names[stream], on ? "starts" : "stops");
  rings[stream].on = on;
  if (wake) SetEvent(wake);
}

static u32 waiting(int s) { return (ring_in(&rings[s]) - rings[s].out) / (u32)channels[s]; }      /* frames */
static int speaking(void) { return waiting(AA_GUIDANCE) || waiting(AA_SPEECH); }

/* ---- whose the sound is ---- */
typedef unsigned char (*member)(void *);               /* a bool member function: only the low byte counts */
static void *resources, *media;
static member ask, stopped, ask_info, give_info;
static unsigned char (*device_id)(void *, int, DWORD *), (*mute)(void *, int);
static volatile int returned, wish, wish_new;
static int quiet_req;
static volatile u32 info_state;                        /* (gen << 1) | ours */
static volatile int mic_on;                            /* the phone listens: the car's source for directions is not asked for meanwhile */
static inline int sound_is_ours(void) { return __atomic_load_n(&sound_ours, __ATOMIC_ACQUIRE); }
static inline int info_is_ours(void) { return (int)(__atomic_load_n(&info_state, __ATOMIC_ACQUIRE) & 1u); }
static void info_set(int on)
{
  u32 cur = __atomic_load_n(&info_state, __ATOMIC_ACQUIRE);
  for (;;) {
    u32 next = on ? ((cur + 2u) | 1u) : (cur & ~1u);
    if (__atomic_compare_exchange_n(&info_state, &cur, next, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) break;
  }
}

/* AbstractQVICIFResourceStatCallBack: a destructor and 13 calls, each with one answer. They may come on any thread; the answers
 * to a question come on ours, before the question returns. */
#define CALL(n, what, ...) static void call##n(void *self, int a) { (void)self; a &= 0xFF; LOGD("[sound] the car: " what ": %d", a); __VA_ARGS__; }
CALL(0, "?", (void)a)
CALL(1, "second output", info_set(a != 0))
CALL(2, "second output given back", info_set(0))
CALL(3, "second output has changed", info_set(a != 0))
static void call4(void *self, int a) { static int before = -1; (void)self; a &= 0xFF; if (a != before) LOGD("[sound] the car: its sound: %d", a); before = a; __atomic_store_n(&sound_ours, a, __ATOMIC_RELEASE); }
CALL(5, "its sound given back", __atomic_store_n(&sound_ours, 0, __ATOMIC_RELEASE))
CALL(6, "its sound has changed", int was = __atomic_exchange_n(&sound_ours, a, __ATOMIC_ACQ_REL); if (a && !was) __atomic_store_n(&returned, 1, __ATOMIC_RELEASE); if (wake) SetEvent(wake))      /* ours first: who sees `returned` must find the sound ours */
CALL(7, "first microphone", (void)a)
CALL(8, "first microphone given back", (void)a)
CALL(9, "first microphone has changed", (void)a)
CALL(10, "microphone", (void)a)                         /* never asked for, see mic.c */
CALL(11, "microphone given back", (void)a)
CALL(12, "microphone has changed", (void)a)
CALL(13, "something else", (void)a)
static void *const calls[14] = { (void *)call0, (void *)call1, (void *)call2, (void *)call3, (void *)call4, (void *)call5, (void *)call6,
                                 (void *)call7, (void *)call8, (void *)call9, (void *)call10, (void *)call11, (void *)call12, (void *)call13 };
static const void *const listener[1] = { calls };

static int find_owner(void)
{
  void *(*stat)(void) = qvi("?GetInstance@QVICIFResourceStat@@SAPAV1@XZ");
  void *(*med)(void) = qvi("?GetInstance@QVICIFMedia@@SAPAV1@XZ");
  unsigned char (*listen)(void *, const void *) = qvi("?SetOnEventCallback@QVICIFResourceStat@@QAA_NPAVAbstractQVICIFResourceStatCallBack@@@Z");
  int (*priority)(void *) = qvi("?GetAudioPriority@QVICIFResourceStat@@QBA?AW4QVICIF_AUDIO_PRIORITY@QtVictoriaIF_Common@@XZ");
  ask = qvi("?RequestAudioOutputEntertainment@QVICIFResourceStat@@QBA_NXZ");
  stopped = qvi("?ReportStoppedOutEntertainment@QVICIFResourceStat@@QBA_NXZ");
  ask_info = qvi("?RequestAudioOutputInfotainment@QVICIFResourceStat@@QBA_NXZ");
  give_info = qvi("?ReleaseAudioOutputInfotainment@QVICIFResourceStat@@QBA_NXZ");
  device_id = qvi("?GetWaveDeviceId@QVICIFMedia@@QBA_NW4QVICIF_SOUND_WAVE_DEVICE_TYPE@1@PAK@Z");
  mute = qvi("?RequestSetMuteStatus@QVICIFMedia@@QAA_N_N@Z");
  if (!stat || !med || !listen || !ask || !stopped || !device_id || !mute) return 0;
  lock_in(&qvi_lk);
  resources = stat();
  media = med();
  int heard = (resources && media) ? (listen(resources, listener) & 0xFF) : 0;
  int prio = (resources && media && priority) ? priority(resources) : -1;
  lock_out(&qvi_lk);
  if (!resources || !media) return 0;
  LOG("[sound] audio priority %d (0 is media), the car's answers are heard: %d", prio, heard);
  return heard;
}

void sound_mic(int on) { __atomic_store_n(&mic_on, on != 0, __ATOMIC_RELEASE); if (on && voice_wake) SetEvent(voice_wake); }

DWORD sound_device(int type, const char *what)
{
  DWORD d = 0xFFFFFFFFu;
  for (int i = 0; i < 40 && !__atomic_load_n(&owner_ready, __ATOMIC_ACQUIRE); i++) Sleep(25);
  if (!__atomic_load_n(&owner_ready, __ATOMIC_ACQUIRE)) {
    LOGD("[sound] wave device for %s (type %d): owner not ready yet", what, type);
    return 0xFFFFFFFFu;
  }
  lock_in(&qvi_lk);
  int ok = media && device_id && (device_id(media, type, &d) & 0xFF);
  lock_out(&qvi_lk);
  LOGD("[sound] wave device for %s (type %d): %s %d", what, type, ok ? "" : "none told,", (int)d);
  return ok ? d : 0xFFFFFFFFu;
}

/* ---- mixing ---- */
static int music_level = 256;
/* Where speech goes. Mixed into the music, as ever; or, with the setting for it, on the car's own source for directions (guide.c), which
 * the car plays with a volume of its own. One prompt at a time: asked for when speech comes, held meanwhile, and mixed after all if the
 * car refuses or does not answer. Only voice_thread changes it, with voice_lk held, so that the mix is not in the middle of the same speech. */
enum { V_MIX, V_IDLE, V_WAITING, V_OWN };
static int voice_level(void) { int v = g_set.voice_volume; return (v < 50 ? 50 : v > 300 ? 300 : v) * 256 / 100; }      /* the setting: speech comes softer from the phone than music; what gets too loud is cut off at the top, not wrapped */
static volatile int voice_way = V_MIX;
static lock voice_lk;

/* adds a stream to the mix, brought to the output's rate; a stream starts with some in hand, see `ways`, and again after a gap */
static int add(int s, int *mix, int frames, u32 rate, int level)
{
  ring *r = &rings[s];
  u32 step = (rates[s] << 16) / rate, have = waiting(s);
  int c = channels[s];
  if (!r->playing) {
    int w = way;
    u32 last = __atomic_load_n(&r->last, __ATOMIC_ACQUIRE);
    u32 now = GetTickCount();
    if (have < rates[s] / 100 * (s == AA_MEDIA ? ways[w].hand : ways[w].speech_hand) / 10 && !(have && (int)(now - last) > (int)(s == AA_MEDIA ? ways[w].quiet : ways[w].speech_quiet))) return 0;
    if (r->dry && GetTickCount() - r->dry < 3000) { r->holes++; r->hole_ms += GetTickCount() - r->dry; }
    r->playing = 1; r->pos = 0; r->dry = 0;
  }
  if (s == AA_MEDIA && have > rates[s] / 1000 * ways[way].most) {    /* the phone's clock runs faster, or something held us up. Speech is never cut */
    u32 cut = have - rates[s] / 1000 * ways[way].left;
    ring_set_out(r, r->out + cut * (u32)c); have -= cut;
    LOGD("[sound] %s was %u ms behind, brought up", names[s], cut * 1000 / rates[s]);
  }
  u32 out = r->out;                                    /* told to the other thread once for all the frames, not sample by sample */
  for (int i = 0; i < frames; i++) {
    if (have < 2) {
      { u32 dt = GetTickCount(); r->playing = 0; ring_set_out(r, ring_in(r)); r->dry = r->on ? (dt ? dt : 1) : 0; }
      if (r->on && r->gaps++ < 40) LOGD("[sound] %s: nothing more to play at the moment", names[s]);
      return 1;
    }
    u32 at = out;
    int f = (int)(r->pos >> 8);                        /* 0 to 255 */
    int a = r->s[at % RING], b = r->s[(at + (u32)c) % RING], left = a + ((b - a) * f >> 8), right = left;
    if (c == 2) { a = r->s[(at + 1) % RING]; b = r->s[(at + 3) % RING]; right = a + ((b - a) * f >> 8); }
    mix[2 * i] += left * level >> 8;
    mix[2 * i + 1] += right * level >> 8;
    r->pos += step;
    u32 whole = r->pos >> 16;
    r->pos &= 0xFFFF;
    if (whole > have) whole = have;
    out += whole * (u32)c; have -= whole;
  }
  ring_set_out(r, out);
  return 1;
}

static void fill(short *out, u32 rate, int with_music)
{
  static int mix[FRAMES * 2];
  memset(mix, 0, sizeof mix);
  int voice = 0;
  if (__atomic_load_n(&voice_way, __ATOMIC_ACQUIRE) == V_MIX) {
    lock_in(&voice_lk);
    if (voice_way == V_MIX) voice = add(AA_GUIDANCE, mix, FRAMES, rate, voice_level()) | add(AA_SPEECH, mix, FRAMES, rate, voice_level());
    lock_out(&voice_lk);
  }
  music_level += voice ? (music_level > 90 ? -16 : 0) : music_level < 256 ? 4 : 0;       /* softer while somebody speaks */
  if (music_level > 256) music_level = 256;
  if (with_music) add(AA_MEDIA, mix, FRAMES, rate, music_level);
  else { ring_set_out(&rings[AA_MEDIA], ring_in(&rings[AA_MEDIA])); rings[AA_MEDIA].playing = 0; }
  for (int i = 0; i < FRAMES * 2; i++) out[i] = (short)(mix[i] > 32767 ? 32767 : mix[i] < -32768 ? -32768 : mix[i]);
}

/* ---- playing ---- */
static int (*w_open)(HANDLE *, UINT, const wave_format *, DWORD, DWORD, DWORD);
static int (*w_prepare)(HANDLE, wave_header *, UINT), (*w_unprepare)(HANDLE, wave_header *, UINT), (*w_write)(HANDLE, wave_header *, UINT);
static int (*w_reset)(HANDLE), (*w_close)(HANDLE);

static int told_state, told_on_main;                   /* what the phone was told last; whether that was on the main output */
static void answer(int state, int by_itself)
{
  told_state = state;
  static const char *const n[] = { "0", "gain", "gain for a moment", "loss", "loss, softly", "loss for a moment", "6", "directions only" };
  LOG("[sound] the phone is told: %s%s", n[state & 7], by_itself ? ", because the car says so" : "");
  session_audio_focus(state, by_itself);
}

static int music_wanted;                               /* the phone has asked for the sound and not given it back */
static int speech_open, speech_held;                   /* the output is open for speech alone, without a wish for music; the phone has not given that sound back yet */
static int info_kept, info_release_pending;
static u32 info_release_at;

static void release_info(void)
{
  u32 s = __atomic_load_n(&info_state, __ATOMIC_ACQUIRE);
  int r = -1;
  if (give_info && resources) {
    lock_in(&qvi_lk);
    r = give_info(resources) & 0xFF;
    lock_out(&qvi_lk);
  }
  LOG("[sound] the second output is given back: %d", r);
  if (r == 1) {
    info_release_pending = 0;
    __atomic_compare_exchange_n(&info_state, &s, s & ~1u, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED);
  } else {
    info_release_pending = 1;
    info_release_at = GetTickCount();
  }
}

static void wishes(void)
{
  int do_quiet, has_wish, w;
  lock_in(&focus_lk);
  do_quiet = quiet_req;
  quiet_req = 0;
  if (do_quiet) { __atomic_store_n(&quiet, 0, __ATOMIC_RELEASE); if (voice_wake) SetEvent(voice_wake); }
  has_wish = wish_new;
  w = wish;
  wish_new = 0;
  lock_out(&focus_lk);
  if (do_quiet) {                                      /* the session is over */
    music_wanted = 0; speech_open = speech_held = 0; info_kept = 0; info_release_pending = 0; __atomic_store_n(&returned, 0, __ATOMIC_RELEASE); told_state = 0; told_on_main = 0;
    lock_in(&aac_lk); aac_rd = aac_in; aac_stop_req = aac_tell_req = 0; aac_reset_req = 1; lock_out(&aac_lk);
    for (int i = 0; i < AA_STREAMS; i++) { ring_set_out(&rings[i], ring_in(&rings[i])); rings[i].playing = rings[i].on = 0; rings[i].dry = 0; }
  }
  if (!info_is_ours()) info_release_pending = 0;
  if (told_on_main && told_state != AA_FOCUS_LOSS && told_state != 0 && !sound_is_ours()) { LOG("[sound] another source has the car's sound now"); told_on_main = 0; answer(AA_FOCUS_LOSS, 1); }
  if (!sound_is_ours()) speech_open = speech_held = 0;
  if (__atomic_exchange_n(&returned, 0, __ATOMIC_ACQUIRE)) { if (music_wanted && sound_is_ours()) { LOG("[sound] the car's sound is ours again"); told_on_main = 1; answer(AA_FOCUS_GAIN, 1); } }
  if (!has_wish) return;
  LOG("[sound] the phone %s", w == 1 ? "wants the sound" : w == 2 ? "wants the sound for a moment" : w == 3 ? "wants to speak over other sound" : "gives the sound back");
  if (w == 1) {
    if (!sound_is_ours() && resources) {
      lock_in(&qvi_lk);
      int r = ask(resources) & 0xFF;
      lock_out(&qvi_lk);
      for (int i = 0; i < 20 && !sound_is_ours(); i++) Sleep(25);
      LOG("[sound] asked the car for its sound: %d, it is %s", r, sound_is_ours() ? "ours" : "another's");
    }
    music_wanted = 1;
    int ours = sound_is_ours();
    told_on_main = ours;
    answer(ours ? AA_FOCUS_GAIN : AA_FOCUS_LOSS, 0);
  } else if (w == 2 || w == 3) {
    if (sound_is_ours()) {                             /* what is allowed has to be heard, also when no music was asked for since the phone came, or since a call */
      told_on_main = 1;
      speech_open = speech_held = 1;
      answer(w == 2 ? AA_FOCUS_GAIN_TRANSIENT : AA_FOCUS_GUIDANCE, 0);
      return;
    }
    if (g_set.radio_guidance && ask_info && give_info && !info_is_ours()) {
      lock_in(&qvi_lk);
      int r = ask_info(resources) & 0xFF;
      lock_out(&qvi_lk);
      for (int i = 0; i < 12 && !info_is_ours(); i++) Sleep(25);
      LOG("[sound] asked the car for its second output: %d, it is %s", r, info_is_ours() ? "ours" : "not ours");
    }
    int info = info_is_ours();
    info_kept = info;
    if (info) info_release_pending = 0;
    told_on_main = 0;
    answer(!info ? AA_FOCUS_LOSS : w == 2 ? AA_FOCUS_GAIN_TRANSIENT : AA_FOCUS_GUIDANCE, 0);
  } else {
    if (!sound_is_ours()) music_wanted = 0;            /* else it is kept, silent: the phone gives it back after every song and direction */
    info_kept = speech_held = 0;
    told_on_main = 0;
    answer(AA_FOCUS_LOSS, 0);
  }
}

/* plays until the output is not ours any more, or there is nothing left to say on the second one; 0: it does not work */
static int play_on(int music)
{
  static const DWORD tries[] = { 48000, 44100 };
  HANDLE out = 0;
  int e = 0, result = 1, k;
  u32 written = 0, idle = GetTickCount(), short_of = 0;
  if (music && info_is_ours()) {                       /* what is spoken is mixed into the music from here on: the second output is not held beside it */
    info_kept = 0;
    release_info();
  }
  DWORD device = sound_device(music ? 4 : 3, music ? "music" : "the second output");
  for (k = 0; k < 2; k++) {
    wave_format f = { 1, 2, tries[k], tries[k] * 4, 4, 16, 0 };
    e = w_open(&out, device, &f, 0, 0, 0);
    LOG("[sound] waveOutOpen, device %d, %u Hz: %d (0 is good)", (int)device, tries[k], e);
    if (!e) break;
  }
  if (e) { if (music) speech_open = speech_held = 0; return 0; }
  for (int i = 0; i < BUFFERS; i++) {
    memset(&header[i], 0, sizeof header[i]);
    header[i].data = (char *)samples[i];
    header[i].length = FRAMES * 4;
    if ((e = w_prepare(out, &header[i], sizeof header[i]))) {
      LOGE("[sound] waveOutPrepareHeader: %d", e);
      if (w_unprepare) for (int j = 0; j < i; j++) w_unprepare(out, &header[j], sizeof header[j]);
      w_close(out);
      if (music) speech_open = speech_held = 0;
      return 0;
    }
    header[i].flags |= DONE;
  }
  if (music && mute) {
    lock_in(&qvi_lk);
    int mr = mute(media, 0) & 0xFF;
    lock_out(&qvi_lk);
    LOG("[sound] mute off: %d", mr);
  }
  for (int i = 0; ; i = (i + 1) % BUFFERS) {
    u32 t = GetTickCount();
    if (written > BUFFERS && (__atomic_load_n(&header[i].flags, __ATOMIC_ACQUIRE) & DONE)) { int all = 1; for (int j = 0; j < BUFFERS; j++) all &= (int)(__atomic_load_n(&header[j].flags, __ATOMIC_ACQUIRE) & DONE); if (all) short_of++; }
    while (!(__atomic_load_n(&header[i].flags, __ATOMIC_ACQUIRE) & DONE)) {
      if (GetTickCount() - t > 3000) { LOGE("[sound] the output has stopped taking anything"); result = 0; goto done; }
      if (music ? !sound_is_ours() : !info_is_ours()) { if (wake) SetEvent(wake); goto done; }
      Sleep(3);
    }
    wishes();
    if (music) {
      if (!sound_is_ours()) { speech_open = speech_held = 0; break; }
      if (music_wanted || speech_held || speaking()) idle = GetTickCount();
      if (!music_wanted && (!speech_open || GetTickCount() - idle > 1500)) { speech_open = 0; break; }
    } else {
      if (sound_is_ours() || !info_is_ours()) break;
      if (speaking() || info_kept) idle = GetTickCount();
      if (GetTickCount() - idle > 1500) break;
    }
    if (music) aac_drain(4096);
    fill(samples[i], tries[k], music);
    header[i].flags &= ~(DWORD)DONE;
    if ((e = w_write(out, &header[i], sizeof header[i]))) { LOGE("[sound] waveOutWrite: %d", e); result = 0; break; }
    if (++written % 3000 == 0) LOGD("[sound] 30 s played; the output ran dry %u times; holes so far: music %u (%u ms), speech %u (%u ms); waiting: %u, %u, %u frames", short_of, rings[0].holes, rings[0].hole_ms,
                                       rings[1].holes + rings[2].holes, rings[1].hole_ms + rings[2].hole_ms, waiting(0), waiting(1), waiting(2));
  }
done:
  if (music && (!result || !sound_is_ours())) speech_open = speech_held = 0;
  if (w_reset) w_reset(out);
  if (w_unprepare) for (int i = 0; i < BUFFERS; i++) w_unprepare(out, &header[i], sizeof header[i]);
  LOG("[sound] waveOutClose: %d, %u ms were played; holes so far: music %u (%u ms), speech %u (%u ms)", w_close(out), written * 10, rings[0].holes, rings[0].hole_ms, rings[1].holes + rings[2].holes, rings[1].hole_ms + rings[2].hole_ms);
  return result;
}

static DWORD sound_thread(void *unused)
{
  int failed = 0;
  (void)unused;
  Sleep(1200);
  HANDLE dll = dll_load("coredll.dll");
  w_open = dll_function(dll, "waveOutOpen"); w_close = dll_function(dll, "waveOutClose");
  w_prepare = dll_function(dll, "waveOutPrepareHeader"); w_unprepare = dll_function(dll, "waveOutUnprepareHeader");
  w_write = dll_function(dll, "waveOutWrite"); w_reset = dll_function(dll, "waveOutReset");
  int asks = find_owner();
  __atomic_store_n(&owner_ready, 1, __ATOMIC_RELEASE);
  if (!asks) LOGE("[sound] nobody to ask for the car's sound: there will be none");
  else for (int i = 0; i < 6; i++) sound_device(i, "type");
  __atomic_store_n(&ready, asks && w_open && w_close && w_prepare && w_write, __ATOMIC_RELEASE);
  if (voice_wake) SetEvent(voice_wake);
  for (;;) {
    if (wake) WaitForSingleObject(wake, 100); else Sleep(100);
    if (!__atomic_load_n(&ready, __ATOMIC_ACQUIRE)) {
      int has_wish;
      lock_in(&focus_lk); has_wish = wish_new; wish_new = 0; lock_out(&focus_lk);
      if (has_wish) answer(AA_FOCUS_LOSS, 0);
      continue;
    }
    wishes();
    int music = sound_is_ours() && (music_wanted || speech_open), second = !sound_is_ours() && info_is_ours() && (!info_release_pending || speaking() || info_kept);
    if (failed > 5) { music = second = 0; }
    if (music) aac_drain(4096);
    else aac_discard();
    if (music) {
      failed = play_on(1) ? 0 : failed + 1;
      if (!sound_is_ours()) {
        lock_in(&qvi_lk);
        int sr = stopped(resources) & 0xFF;
        lock_out(&qvi_lk);
        LOG("[sound] stopped, the car is told: %d", sr);
      }
    } else if (second) {
      failed = play_on(0) ? 0 : failed + 1;
      if (info_is_ours() && !info_kept) release_info();
    } else {
      if (info_release_pending && info_is_ours() && GetTickCount() - info_release_at >= 5000) release_info();
      for (int i = 0; i < AA_STREAMS; i++) if (waiting(i) && (i == AA_MEDIA || __atomic_load_n(&voice_way, __ATOMIC_ACQUIRE) == V_MIX)) {      /* nowhere to play it */
        static u32 told;
        if (GetTickCount() - told > 5000) { told = GetTickCount(); LOG("[sound] %s from the phone is not played: the car's sound is another's", names[i]); }
        ring_set_out(&rings[i], ring_in(&rings[i])); rings[i].playing = 0;
      }
    }
    if (failed == 5) { failed++; LOGE("[sound] given up until the app is started again"); }
    if (failed) Sleep(500);
  }
  return 0;
}

/* ---- speech on the car's own source for directions ---- */
#define V_FRAMES 320                                   /* 20 ms at 16000 a second, in one channel, as the car's own Android Auto gives it */
#define V_BUFFERS 8
static void voice_set(int way) { lock_in(&voice_lk); __atomic_store_n(&voice_way, way, __ATOMIC_RELEASE); lock_out(&voice_lk); }
static DWORD voice_device(void)                        /* the wave device called "RG Output"; else the one the car names for its second output */
{
  HANDLE dll = dll_load("coredll.dll");
  UINT (*count)(void) = dll_function(dll, "waveOutGetNumDevs");
  int (*caps)(UINT, void *, UINT) = dll_function(dll, "waveOutGetDevCaps");
  struct { WORD maker, product; DWORD version; wchar_t name[32]; DWORD formats; WORD channels, reserved; DWORD support; } c;
  UINT n = count && caps ? count() : 0;
  for (UINT i = 0; i < n && i < 16; i++) {
    memset(&c, 0, sizeof c);
    if (caps(i, &c, sizeof c)) continue;
    c.name[31] = 0;
    static const wchar_t want[] = L"RG Output";
    int same = 1;
    for (int j = 0; j < 10; j++) same &= c.name[j] == want[j];
    if (same) { LOGD("[sound] wave device %u is \"RG Output\"", i); return i; }
  }
  return sound_device(3, "directions");
}
static volatile int voice_quiet, voice_stop;
static HANDLE voice_th;
static DWORD voice_thread(void *unused)
{
  static short v_samples[V_BUFFERS][V_FRAMES];
  static wave_header v_header[V_BUFFERS];
  static int mix[V_FRAMES * 2];
  HANDLE out = 0;
  u32 talked = 0, asked = 0, played = 0, prompts = 0;
  (void)unused;
  for (;;) {
    int way = voice_way, on = __atomic_load_n(&ready, __ATOMIC_ACQUIRE) && guide_ready();
    int v_stopping = __atomic_load_n(&voice_stop, __ATOMIC_ACQUIRE);
    int v_quiet = __atomic_exchange_n(&voice_quiet, 0, __ATOMIC_ACQUIRE);
    u32 now = GetTickCount();
    if ((!on || v_stopping) && way != V_OWN && way != V_WAITING) {
      if (way != V_MIX) voice_set(V_MIX);
      if (v_stopping) return 0;
      voice_wait(250);
      continue;
    }
    if (speaking()) talked = now;
    int q_pend = v_quiet || __atomic_load_n(&quiet, __ATOMIC_ACQUIRE);
    if (way == V_MIX) { if (!q_pend && now - talked > 1500) voice_set(V_IDLE); voice_wait(100); continue; }      /* that prompt is over: the next one is asked for again */
    if (way == V_IDLE) {
      if (q_pend || now != talked) { voice_wait(200); continue; }
      if (__atomic_load_n(&mic_on, __ATOMIC_ACQUIRE) || !guide_ask()) { voice_set(V_MIX); continue; }
      asked = now; voice_set(V_WAITING);
      continue;
    }
    if (way == V_WAITING) {
      if (v_stopping || v_quiet) { guide_give_back(); voice_set(V_MIX); if (v_stopping) return 0; continue; }
      int r = __atomic_load_n(&mic_on, __ATOMIC_ACQUIRE) ? 2 : guide_reply(), e = -1;
      if (r == 1) {
        wave_format f = { 1, 1, 16000, 32000, 2, 16, 0 };
        e = w_open(&out, voice_device(), &f, 0, 0, 0);
        for (int i = 0; i < V_BUFFERS && !e; i++) {
          memset(&v_header[i], 0, sizeof v_header[i]);
          v_header[i].data = (char *)v_samples[i]; v_header[i].length = V_FRAMES * 2;
          if ((e = w_prepare(out, &v_header[i], sizeof v_header[i]))) {
            if (w_unprepare) for (int j = 0; j < i; j++) w_unprepare(out, &v_header[j], sizeof v_header[j]);
            w_close(out);
            break;
          }
          v_header[i].flags |= DONE;
        }
        if (!e) { if (prompts++ < 200) LOG("[sound] the car's source for directions is ours after %u ms: speech is played there, with the car's volume for it", now - asked); played = 0; voice_set(V_OWN); continue; }
        out = 0;
      }
      if (r || now - asked > 800) {
        LOG("[sound] the car's source for directions: %s. This prompt is mixed into the music, and it is not asked for again for half a minute", r == 1 ? "its wave device does not open" : r == 2 ? "refused, or the phone listens" : "no answer in 800 ms");
        guide_refused(); guide_give_back(); voice_set(V_MIX);
      } else voice_wait(10);
      continue;
    }
    /* V_OWN */
    int all = 1, k = -1, any = 0, more_free = 0, stop = v_stopping || v_quiet || __atomic_load_n(&mic_on, __ATOMIC_ACQUIRE) || !__atomic_load_n(&ready, __ATOMIC_ACQUIRE);
    for (int i = 0; i < V_BUFFERS; i++) { if (__atomic_load_n(&v_header[i].flags, __ATOMIC_ACQUIRE) & DONE) { if (k < 0) k = i; else more_free = 1; } else all = 0; }
    if (k >= 0 && !stop) {
      memset(mix, 0, sizeof mix);
      lock_in(&voice_lk); any = add(AA_GUIDANCE, mix, V_FRAMES, 16000, voice_level()) | add(AA_SPEECH, mix, V_FRAMES, 16000, voice_level()); lock_out(&voice_lk);
      if (any) {
        for (int i = 0; i < V_FRAMES; i++) v_samples[k][i] = (short)(mix[2 * i] > 32767 ? 32767 : mix[2 * i] < -32768 ? -32768 : mix[2 * i]);
        v_header[k].flags &= ~(DWORD)DONE;
        if (w_write(out, &v_header[k], sizeof v_header[k])) { LOGE("[sound] the source for directions takes nothing"); stop = 1; } else played += 20;
      }
    }
    if (stop || (all && !any && now - talked > 1500)) {      /* said, or the phone listens now: the rest of it is mixed */
      if (w_reset) w_reset(out);
      if (w_unprepare) for (int i = 0; i < V_BUFFERS; i++) w_unprepare(out, &v_header[i], sizeof v_header[i]);
      w_close(out); out = 0;
      guide_give_back();
      LOGD("[sound] %u ms of speech were played on the car's source for directions", played);
      voice_set(stop ? V_MIX : V_IDLE);
      if (v_stopping) return 0;
      continue;
    }
    if (!(any && more_free)) voice_wait(any ? 5 : 15);
  }
}

void sound_focus(int w) { lock_in(&focus_lk); wish = w; wish_new = 1; lock_out(&focus_lk); if (wake) SetEvent(wake); }
void sound_quiet(void) { __atomic_fetch_add(&aac_epoch, 1, __ATOMIC_RELEASE); lock_in(&focus_lk); quiet_req = 1; wish_new = 0; __atomic_store_n(&quiet, 1, __ATOMIC_RELEASE); lock_out(&focus_lk); __atomic_store_n(&voice_quiet, 1, __ATOMIC_RELEASE); if (wake) SetEvent(wake); if (voice_wake) SetEvent(voice_wake); }
void sound_end(void)
{
  __atomic_store_n(&voice_stop, 1, __ATOMIC_RELEASE);
  sound_quiet();
  if (voice_th) {
    if (WaitForSingleObject(voice_th, 1000) == WAIT_TIMEOUT) LOGE("[sound] voice thread did not stop in 1 s");
    CloseHandle(voice_th);
    voice_th = 0;
  }
}
void sound_start(void)
{
  lock_init(&lk); lock_init(&aac_lk); lock_init(&qvi_lk); lock_init(&focus_lk); lock_init(&voice_lk);
  wake = CreateEventW(0, 0, 0, 0);
  if (!wake) LOGE("[sound] no wake event");
  voice_wake = CreateEventW(0, 0, 0, 0);
  if (!voice_wake) LOGE("[sound] no voice wake event");
  thread_start("sound", sound_thread, 0, 0, 235);
  voice_th = thread_start("voice", voice_thread, 0, 0, 235);
}
