/* mic.c - the car's microphone, 16 kHz mono, for as long as the phone wants it. A phone does not work with a unit that has none (Android
 * Auto 18.2 hangs up: "No audio/mic"), so one is always offered: switched off, or while it does not work, the phone gets silence.
 *
 * It is opened and closed, and the car is not asked for it: the car's own Android Auto does the same. Asked for
 * (RequestAudioInputEntertainment), it is "information source 12", and while an app has that one the car's HMI manager refuses a telephone
 * call its sound: nobody hears anybody. And what the car has given it takes back, for its own voice control say, in the middle of a
 * question. Nor is the noise canceler asked for (RequestStartNoiseCanceler): it sets the mode of the one microphone that calls have too,
 * and nothing sets it back. */
#include "unit.h"
typedef struct { WORD tag, channels; DWORD rate, bytes_per_second; WORD block, bits, extra; } wave_format;
typedef struct wave_header { char *data; DWORD length, recorded, user, flags, loops; struct wave_header *next; DWORD reserved; } wave_header;
#define DONE 1
#define SAMPLES 1024                                   /* 64 ms */
#define BUFFERS 4
DWORD sound_device(int type, const char *what);
static short samples[BUFFERS][SAMPLES];
static wave_header header[BUFFERS];
static volatile int wanted;
static HANDLE wake;
static int (*w_open)(HANDLE *, UINT, const wave_format *, DWORD, DWORD, DWORD);
static int (*w_prepare)(HANDLE, wave_header *, UINT), (*w_unprepare)(HANDLE, wave_header *, UINT), (*w_add)(HANDLE, wave_header *, UINT);
static int (*w_start)(HANDLE), (*w_reset)(HANDLE), (*w_close)(HANDLE);

static void silence(u32 ms, int watch_on)              /* 0: as long as the phone listens */
{
  static const short none[SAMPLES];
  u32 t0 = GetTickCount();
  while (__atomic_load_n(&wanted, __ATOMIC_ACQUIRE) && (!ms || GetTickCount() - t0 < ms)) {
    if (!ms && watch_on && __atomic_load_n(&g_set.mic, __ATOMIC_ACQUIRE)) break;
    session_mic(none, SAMPLES);
    Sleep(SAMPLES / 16);
  }
}

/* 1: until the phone has heard enough, or it was switched off; 0: it does not open, or has stopped */
static int listen(DWORD device)
{
  HANDLE in = 0;
  wave_format f = { 1, 1, 16000, 32000, 2, 16, 0 };
  u32 sent = 0, t0 = GetTickCount(), last = t0;
  int e, peak = 0, good = 1, prep = 0, added = 0;
  e = w_open(&in, device, &f, 0, 0, 0);
  LOG("[mic] waveInOpen, device %d: %d (0 is good)", (int)device, e);
  if (e && device != 0xFFFFFFFFu) { e = w_open(&in, 0xFFFFFFFFu, &f, 0, 0, 0); LOG("[mic] waveInOpen, any device: %d", e); }
  if (e) return 0;
  sound_mic(1);
  for (int i = 0; i < BUFFERS; i++) {
    memset(&header[i], 0, sizeof header[i]);
    header[i].data = (char *)samples[i]; header[i].length = SAMPLES * 2;
    int a = w_prepare(in, &header[i], sizeof header[i]);
    if (a) { LOGE("[mic] buffer %d prepare: %d", i, a); good = 0; break; }
    prep++;
    int b = w_add(in, &header[i], sizeof header[i]);
    if (b) { LOGE("[mic] buffer %d add: %d", i, b); good = 0; break; }
    added++;
  }
  if (good) {
    e = w_start(in);
    LOGD("[mic] waveInStart: %d", e);
    if (e) good = 0;
  }
  if (good) {
    for (int i = 0; __atomic_load_n(&wanted, __ATOMIC_ACQUIRE) && __atomic_load_n(&g_set.mic, __ATOMIC_ACQUIRE); ) {
      if (!(__atomic_load_n(&header[i].flags, __ATOMIC_ACQUIRE) & DONE)) {
        if (GetTickCount() - last > 1000) { LOGE("[mic] nothing has come from it for a second"); good = 0; break; }
        Sleep(5);
        continue;
      }
      last = GetTickCount();
      int n = (int)(header[i].recorded / 2);
      if (n > SAMPLES) n = SAMPLES;
      for (int k = 0; k < n; k += 7) { int v = samples[i][k]; if (v < 0) v = -v; if (v > peak) peak = v; }
      if (n) session_mic(samples[i], n);
      sent += (u32)n;
      header[i].flags &= ~(DWORD)DONE; header[i].recorded = 0;
      if ((e = w_add(in, &header[i], sizeof header[i]))) { LOGE("[mic] waveInAddBuffer: %d", e); good = 0; break; }
      i = (i + 1) % BUFFERS;
    }
  }
  if (added > 0) w_reset(in);
  for (int i = 0; i < prep; i++) w_unprepare(in, &header[i], sizeof header[i]);
  w_close(in);
  sound_mic(0);
  LOG("[mic] closed: %u samples in %u ms, the loudest %d of 32767", sent, GetTickCount() - t0, peak);
  return good;
}

static DWORD mic_thread(void *unused)
{
  (void)unused;
  Sleep(1500);
  HANDLE dll = dll_load("coredll.dll");
  w_open = dll_function(dll, "waveInOpen"); w_close = dll_function(dll, "waveInClose"); w_prepare = dll_function(dll, "waveInPrepareHeader"); w_unprepare = dll_function(dll, "waveInUnprepareHeader");
  w_add = dll_function(dll, "waveInAddBuffer"); w_start = dll_function(dll, "waveInStart"); w_reset = dll_function(dll, "waveInReset");
  int can = w_open && w_close && w_prepare && w_unprepare && w_add && w_start && w_reset;
  for (;;) {
    if (!__atomic_load_n(&wanted, __ATOMIC_ACQUIRE)) { WaitForSingleObject(wake, 1000); continue; }
    if (!can || !__atomic_load_n(&g_set.mic, __ATOMIC_ACQUIRE)) { LOG("[mic] the phone gets silence: %s", can ? "it is switched off" : "the unit has none that we know"); silence(0, can); continue; }
    DWORD dev = sound_device(0, "the microphone");
    int tries = 0;
    while (__atomic_load_n(&wanted, __ATOMIC_ACQUIRE) && __atomic_load_n(&g_set.mic, __ATOMIC_ACQUIRE) && !listen(dev)) {
      u32 wait = ++tries <= 6 ? 500 : 2000;
      LOG("[mic] opened again in %u ms, silence for the phone until then", wait);
      silence(wait, 0);
      if (dev == 0xFFFFFFFFu) dev = sound_device(0, "the microphone");
    }
  }
  return 0;
}
void mic_open(int on) { int v = !!on; if (__atomic_exchange_n(&wanted, v, __ATOMIC_ACQ_REL) == v) return; LOG("[mic] the phone %s the microphone", on ? "wants" : "no longer wants"); if (wake) SetEvent(wake); }
void mic_start(void) { wake = CreateEventW(0, 0, 0, 0); if (!wake) { LOGE("[mic] no wake event: microphone disabled"); return; } thread_start("microphone", mic_thread, 0, 0, 240); }
