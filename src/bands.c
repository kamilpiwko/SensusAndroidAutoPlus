/* bands.c - the rows of one picture painted by two threads. The display's memory takes a little at a time and lets the processor wait for it: two
 * processors wait side by side. The one who asks paints as well, and takes all of the rows when the helper does not get to run, so
 * nothing is ever slower than it was, and nothing depends on the helper. See cluster.h. */
#include "cluster.h"

enum { NONE, OFFERED, TAKEN, STRIPE = 16 };
static volatile int offer, at;                         /* at: the next row that nobody has */
static int rows;
static void (*work)(int who, int from, int to);
static HANDLE go, done, second;
static volatile int tried, opening;
static int died_last;

int bands_died(void) { return died_last; }

static void drop_helper(void)
{
  HANDLE g = go, d = done, s = second;
  go = done = second = 0;
  __sync_synchronize();
  if (g) CloseHandle(g);
  if (d) CloseHandle(d);
  if (s) CloseHandle(s);
}

static void wait_helper_out(void)
{
  for (u32 t = GetTickCount(); __atomic_load_n(&offer, __ATOMIC_ACQUIRE) != NONE; Sleep(1)) {
    DWORD sr = second ? WaitForSingleObject(second, 0) : 0;
    if (sr == 0) break;
    if (sr != 0x102u && GetTickCount() - t >= 1000) break;
  }
}

static u32 stripes(int who)
{
  u32 n = 0;
  for (int from; (from = __sync_fetch_and_add(&at, STRIPE)) < rows; n++) work(who, from, from + STRIPE < rows ? from + STRIPE : rows);
  return n;
}
static DWORD helper(void *unused)
{
  (void)unused;
  touch_stack(4);
  for (;;) {
    WaitForSingleObject(go, INFINITE);
    if (!__sync_bool_compare_and_swap(&offer, OFFERED, TAKEN)) continue;      /* that picture was finished without it */
    stripes(1);
    __sync_synchronize();
    __atomic_store_n(&offer, NONE, __ATOMIC_RELEASE);
    SetEvent(done);
  }
  return 0;
}

int bands_open(void)                                   /* once, and never closed: it sleeps when there is nothing to paint */
{
  if (__atomic_load_n(&tried, __ATOMIC_ACQUIRE)) return __atomic_load_n(&go, __ATOMIC_ACQUIRE) != 0;
  while (__atomic_exchange_n(&opening, 1, __ATOMIC_ACQUIRE)) Sleep(1);
  if (!__atomic_load_n(&tried, __ATOMIC_ACQUIRE)) {
    HANDLE g = CreateEventW(0, 0, 0, 0), d = CreateEventW(0, 0, 0, 0);
    if (g && d) {
      go = g; done = d;
      __sync_synchronize();
      second = thread_start("map's second painter", helper, 0, 64 * 1024, 252);      /* as the one it helps */
      if (second) {
        __atomic_store_n(&tried, 1, __ATOMIC_RELEASE);
        __atomic_store_n(&opening, 0, __ATOMIC_RELEASE);
        return 1;
      }
    }
    LOGE("[bands] no second painter: one paints all of it");
    go = done = second = 0;
    if (g) CloseHandle(g);
    if (d) CloseHandle(d);
    __atomic_store_n(&tried, 1, __ATOMIC_RELEASE);
  }
  int ok = __atomic_load_n(&go, __ATOMIC_ACQUIRE) != 0;
  __atomic_store_n(&opening, 0, __ATOMIC_RELEASE);
  return ok;
}

u32 bands_paint(void (*fn)(int who, int from, int to), int n)      /* one asks at a time. It returns when every row is painted and nobody is at them any more; the stripes the helper did */
{
  static u32 missed;
  u32 mine;
  int offered = 0;
  died_last = 0;
  if (!fn || n <= 0) return 0;
  if (n > 0x7FFFFFFF - STRIPE) n = 0x7FFFFFFF - STRIPE;
  work = fn; rows = n; at = 0;
  __sync_synchronize();
  if (go && n > STRIPE) { offer = OFFERED; __sync_synchronize(); SetEvent(go); offered = 1; }
  mine = stripes(0);
  if (offered) {
    if (!__sync_bool_compare_and_swap(&offer, OFFERED, NONE)) {
      for (;;) {
        DWORD r = WaitForSingleObject(done, 100);      /* it is at its last rows, which must not be let go under it: no way out before. Only if it has died: it touches nothing any more */
        if (r == 0) break;
        if (r != 0x102u) {
          LOGE("[bands] waiting for the second painter failed (%u): one paints all of it from now on", (unsigned)r);
          wait_helper_out();
          if (second && WaitForSingleObject(second, 0) == 0) drop_helper(); else go = 0;
          died_last = 1;
          break;
        }
        DWORD sr = WaitForSingleObject(second, 0);
        if (sr == 0x102u) continue;
        if (sr == 0) {
          LOGE("[bands] the second painter has died: one paints all of it from now on");
          drop_helper();
        } else {
          LOGE("[bands] checking the second painter failed (%u): one paints all of it from now on", (unsigned)sr);
          wait_helper_out();
          if (second && WaitForSingleObject(second, 0) == 0) drop_helper(); else go = 0;
        }
        died_last = 1;
        break;
      }
      __atomic_store_n(&offer, NONE, __ATOMIC_RELEASE);
    } else if ((++missed & 63u) == 0 && second) {
      DWORD sr = WaitForSingleObject(second, 0);
      if (sr == 0) {
        LOGE("[bands] the second painter has died: one paints all of it from now on");
        drop_helper();
      } else if (sr != 0x102u) {
        LOGE("[bands] checking the second painter failed (%u): one paints all of it from now on", (unsigned)sr);
        go = 0;
      }
    }
  }
  __sync_synchronize();
  if (died_last) return 0;
  u32 total = (u32)((n + STRIPE - 1) / STRIPE);
  return total > mine ? total - mine : 0;
}
