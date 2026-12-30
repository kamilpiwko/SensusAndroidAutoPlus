/* fingers.c - see fingers.h. Whole numbers only; where a finger is going is kept in sixteenths of a unit. */
#include "fingers.h"

typedef struct {
  unsigned seen_id;                                    /* the screen's number for it, which may change */
  int id, x, y, told_x, told_y;                        /* the phone's number; where it is; what the phone was last told */
  int vx, vy;                                          /* its way in one sample, in sixteenths */
  int gone, jumps;                                     /* it is no longer reported; samples held back as jumps */
  int x0, y0, went;                                    /* where it came down, and whether it has left that place: else it is a tap */
  unsigned gone_at;
} track;

static track tr[FINGERS_MOST];
static volatile int n_tr;
static long long near2, jump2, pair2;                  /* squares: found again within; a jump from; a pairing is doubted from */
static fingers_count count;

void fingers_reset(int wide)
{
  if (wide < 100) wide = 100;
  long long again = wide * 80 / 768, jump = wide * 120 / 768, pair = wide * 40 / 768;      /* 80, 120 and 40 points of a screen 768 wide */
  near2 = again * again; jump2 = jump * jump; pair2 = pair * pair;
  __atomic_store_n(&n_tr, 0, __ATOMIC_RELEASE);
  count = (fingers_count){ 0 };
}
int fingers_down(void) { return __atomic_load_n(&n_tr, __ATOMIC_ACQUIRE); }
const fingers_count *fingers_counted(void) { return &count; }

static long long far2(long long ax, long long ay, long long bx, long long by) { return (ax - bx) * (ax - bx) + (ay - by) * (ay - by); }

static void say(fingers_tell tell, void *ctx, int action, int which)
{
  finger_told all[FINGERS_MOST];
  for (int i = 0; i < n_tr; i++) { all[i].id = tr[i].id; all[i].x = tr[i].told_x; all[i].y = tr[i].told_y; }
  if (tell) tell(ctx, action, which, all, n_tr);
}

static void told_gone(unsigned now, int at_once, fingers_tell tell, void *ctx)
{
  for (int j = 0; j < n_tr; ) {
    if (tr[j].gone && (at_once || now - tr[j].gone_at >= FINGERS_HOLD_MS || (n_tr == 1 && !tr[j].went))) {      /* a tap is not kept waiting */
      say(tell, ctx, n_tr > 1 ? 6 : 1, j);
      for (int k = j; k < n_tr - 1; k++) tr[k] = tr[k + 1];
      __atomic_store_n(&n_tr, n_tr - 1, __ATOMIC_RELEASE);
    } else j++;
  }
}

void fingers_tick(unsigned now_ms, fingers_tell tell, void *ctx) { told_gone(now_ms, 0, tell, ctx); }
void fingers_let_go(fingers_tell tell, void *ctx) { for (int j = 0; j < n_tr; j++) tr[j].gone = 1; told_gone(0, 1, tell, ctx); }

void fingers_sample(const finger_seen *seen, int n, unsigned now, fingers_tell tell, void *ctx)
{
  finger_seen cur[FINGERS_MOST];
  int m = 0;
  if (n < 0) n = 0;
  if (n > FINGERS_MOST) n = FINGERS_MOST;
  for (int i = 0; i < n; i++) {
    int dup = 0;
    for (int j = 0; j < m; j++) if (cur[j].id == seen[i].id) { dup = 1; break; }
    if (!dup) cur[m++] = seen[i];
  }
  n = m;
  count.samples++;

  /* Two fingers known, two reported: which reading moves them least from where they were going? As reported, the two numbers crossed, or one
   * axis exchanged between them. Only asked when the report moves them far; a mirrored reading has to be much better, as it turns the gesture round. */
  if (n == 2 && n_tr == 2 && !tr[0].gone && !tr[1].gone) {
    int a = -1, b = -1;
    for (int i = 0; i < 2; i++) { if (cur[i].id == tr[0].seen_id) a = i; if (cur[i].id == tr[1].seen_id) b = i; }
    if (a >= 0 && b >= 0 && a != b) {
      long long x1 = cur[a].x, y1 = cur[a].y, x2 = cur[b].x, y2 = cur[b].y;
      long long ax = tr[0].x + tr[0].vx / 16, ay = tr[0].y + tr[0].vy / 16, bx = tr[1].x + tr[1].vx / 16, by = tr[1].y + tr[1].vy / 16;
      long long cost[4] = { far2(x1, y1, ax, ay) + far2(x2, y2, bx, by), far2(x2, y2, ax, ay) + far2(x1, y1, bx, by),
                            far2(x2, y1, ax, ay) + far2(x1, y2, bx, by), far2(x1, y2, ax, ay) + far2(x2, y1, bx, by) };
      int best = 0;
      if (cost[0] > pair2) {
        if (cost[1] < cost[0]) best = 1;
        long long plain = cost[best];
        for (int k = 2; k < 4; k++) if (cost[k] * 6 < plain && cost[k] < cost[best]) best = k;
      }
      if (best == 1) { unsigned t = tr[0].seen_id; tr[0].seen_id = tr[1].seen_id; tr[1].seen_id = t; count.crossed++; }
      else if (best == 2) { cur[a].x = (int)x2; cur[b].x = (int)x1; count.mirrored++; }
      else if (best == 3) { cur[a].y = (int)y2; cur[b].y = (int)y1; count.mirrored++; }
    }
  }
  /* The second finger comes down: the one that is known says which reading is right, before the new one is taken up wrongly */
  else if (n == 2 && n_tr == 1 && !tr[0].gone) {
    int a = cur[0].id == tr[0].seen_id ? 0 : cur[1].id == tr[0].seen_id ? 1 : -1;
    if (a >= 0) {
      int b = 1 - a;
      long long x1 = cur[a].x, y1 = cur[a].y, x2 = cur[b].x, y2 = cur[b].y, px = tr[0].x + tr[0].vx / 16, py = tr[0].y + tr[0].vy / 16;
      long long as_said = far2(x1, y1, px, py), other_x = far2(x2, y1, px, py), other_y = far2(x1, y2, px, py);
      if (as_said > pair2) {
        if (other_x * 6 < as_said && other_x <= other_y) { cur[a].x = (int)x2; cur[b].x = (int)x1; count.mirrored++; }
        else if (other_y * 6 < as_said) { cur[a].y = (int)y2; cur[b].y = (int)y1; count.mirrored++; }
      }
    }
  }

  int match[FINGERS_MOST], used[FINGERS_MOST] = { 0 }, any_new = 0;
  for (int i = 0; i < n; i++) match[i] = -1;
  /* Pass 1a: exact seen_id matches first so re-acquire never steals an active contact */
  for (int i = 0; i < n; i++) {
    for (int j = 0; j < n_tr; j++) {
      if (!used[j] && tr[j].seen_id == cur[i].id) {
        match[i] = j; used[j] = 1; tr[j].gone = 0;
        break;
      }
    }
  }
  /* Pass 1b: re-acquire nearby gone tracks before evicting any remaining gone tracks */
  for (int i = 0; i < n; i++) {
    if (match[i] >= 0) continue;
    int k = -1;
    long long best = 0;
    for (int j = 0; j < n_tr; j++) {
      if (used[j] || !tr[j].gone || (n_tr == 1 && !tr[j].went)) continue;      /* a lone finger that never moved was a tap, and this is the next tap */
      long long d = far2(cur[i].x, cur[i].y, tr[j].x, tr[j].y);
      if (d <= near2 && (k < 0 || d < best)) { k = j; best = d; }
    }
    if (k >= 0) {
      tr[k].seen_id = cur[i].id; tr[k].gone = 0; used[k] = 1; match[i] = k;
      count.found_again++;
    } else any_new = 1;
  }
  /* Pass 2a: update all matched tracks */
  for (int i = 0; i < n; i++) {
    if (match[i] < 0) continue;
    track *t = &tr[match[i]];
    if (n_tr == 2 && far2(cur[i].x, cur[i].y, t->x, t->y) > jump2 && t->jumps < 2) {      /* with two only: one finger may be as quick as it likes */
      t->jumps++; count.jumps++; continue; }      /* held back until it says so again */
    t->jumps = 0;
    t->vx = (t->vx + (cur[i].x - t->x) * 16) / 2; t->vy = (t->vy + (cur[i].y - t->y) * 16) / 2;
    t->x = cur[i].x; t->y = cur[i].y;
    if (!t->went && far2(t->x, t->y, t->x0, t->y0) > pair2) t->went = 1;
  }
  /* Pass 2b: evict genuinely unmatched gone tracks once, then add new fingers */
  if (any_new) {
    told_gone(now, 1, tell, ctx);
    for (int i = 0; i < n; i++) {
      if (match[i] >= 0) continue;
      int id = 0, cur_n = n_tr;
      if (cur_n >= FINGERS_SENT) { count.left_out++; continue; }
      for (int j = 0; j < cur_n; j++) if (tr[j].id == id) { id++; j = -1; }
      track *t = &tr[cur_n];
      *t = (track){ 0 };
      t->seen_id = cur[i].id; t->id = id; t->x = t->told_x = t->x0 = cur[i].x; t->y = t->told_y = t->y0 = cur[i].y;
      __atomic_store_n(&n_tr, cur_n + 1, __ATOMIC_RELEASE);
      say(tell, ctx, cur_n + 1 > 1 ? 5 : 0, cur_n);
    }
  }
  for (int j = 0; j < n_tr; j++) {                     /* not reported any more: kept for a moment */
    int still = 0;
    for (int i = 0; i < n; i++) if (cur[i].id == tr[j].seen_id) { still = 1; break; }
    if (!still && !tr[j].gone) { tr[j].gone = 1; tr[j].gone_at = now; }
  }
  int moved[FINGERS_MOST];                             /* one message for each that has moved, by its own number, and in each of them where all are now */
  for (int j = 0; j < n_tr; j++) {
    track *t = &tr[j];
    moved[j] = !t->gone && (t->x != t->told_x || t->y != t->told_y);
    if (moved[j]) { t->told_x = t->x; t->told_y = t->y; }
  }
  for (int j = 0; j < n_tr; j++) if (moved[j]) { count.moves++; say(tell, ctx, 2, j); }
  told_gone(now, 0, tell, ctx);
}
