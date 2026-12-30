/* words.c - see words.h. Qt draws text in a thread other than the page's only on some systems, so it is done there. All functions are looked up:
 * a unit that lacks one shows question marks, as it would without this file.
 * It is drawn three times as large and made smaller here: Qt then fills the outlines of the letters. In small ones Windows cuts off what goes
 * further down than Volvo's font says of itself, and that are the tails of Arabic letters and the vowels below Thai ones. */
#include "words.h"

#ifndef QT
#define QT                                             /* how a method is called: on ARM as any function. The test on a PC has its own */
#define IN_CAR
#endif
typedef struct { u32 at[16]; } object;                 /* room for any of the classes below */
typedef struct { u8 shade[2][WORDS_H][WORDS_W]; char of[2][170], text[170]; int size, stands, wide; volatile int state, last; } slot;     /* asked for by the one thread (state SOON), answered by the other */
static slot slots[4];                                  /* two pictures each: the last one can be shown while the next is drawn */
static volatile int cannot;                            /* this unit's Qt lacks something */
enum { LARGER = 3 };                                  /* so that all are above 64 points, from where on Qt fills outlines */
static struct {
  void *(*string)(void *, const char *, int); QT void (*string_end)(void *);
  QT void *(*image)(void *, int, int, int); QT void (*image_end)(void *), (*fill)(void *, u32); QT const u8 *(*bits)(const void *); QT int (*row)(const void *);
  QT void *(*font)(void *, const void *, int, int, int); QT void (*font_end)(void *), (*font_size)(void *, int);
  QT void *(*measure)(void *, const void *); QT void (*measure_end)(void *); QT void *(*cut)(const void *, void *, const void *, int, int, int);
  QT void *(*colour)(void *, int);
  QT void *(*painter)(void *, void *); QT void (*painter_end)(void *), (*set_font)(void *, const void *), (*set_pen)(void *, const void *), (*draw)(void *, int, int, const void *);
} q;

/* Not tried in a car when it was written, and a fault in the unit's Qt cannot be caught here: a mark is kept while the first line of a run is
 * drawn (words.try). A run that ended there is not followed by another try, and the lines are question marks as they were before. */
#ifdef IN_CAR
static void mark(int on)
{
  wchar_t w[320];
  wsprintfW(w, L"%swords.try", g_data);
  if (!on) { DeleteFileW(w); return; }      /* no log_flush: this is the page's thread, which must not wait */
  DWORD put = 0;
  HANDLE f = CreateFileW(w, GENERIC_WRITE, 0, 0, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL | 0x80000000u, 0);     /* FILE_FLAG_WRITE_THROUGH */
  if (f != INVALID_HANDLE_VALUE) { WriteFile(f, "1", 1, &put, 0); FlushFileBuffers(f); CloseHandle(f); }
}
static int held(void) { wchar_t w[320]; wsprintfW(w, L"%swords.try", g_data); return ihu_file_exists(w); }
#else
static void mark(int on) { (void)on; }
static int held(void) { return 0; }
#endif

static int ready(void)
{
  static int is;                                       /* 1: yes, -1: no */
  if (is) return is > 0;
  if (held()) { is = -1; cannot = 1; LOGE("[words] the last run ended while the unit drew a line of writing: it is left alone, question marks as before (delete data\\words.try to try again)"); return 0; }
  HANDLE c = dll_load("Qt5Core.dll"), g = dll_load("Qt5Gui.dll");
  int all = c && g;
#define GET(f, dll, name) do { *(void **)&q.f = all ? dll_function(dll, name) : 0; if (!q.f) all = 0; } while (0)
  GET(string, c, "?fromUtf8@QString@@SA?AV1@PBDH@Z"); GET(string_end, c, "??1QString@@QAA@XZ");
  GET(image, g, "??0QImage@@QAA@HHW4Format@0@@Z"); GET(image_end, g, "??1QImage@@UAA@XZ"); GET(fill, g, "?fill@QImage@@QAAXI@Z");
  GET(bits, g, "?constBits@QImage@@QBAPBEXZ"); GET(row, g, "?bytesPerLine@QImage@@QBAHXZ");
  GET(font, g, "??0QFont@@QAA@ABVQString@@HH_N@Z"); GET(font_end, g, "??1QFont@@QAA@XZ"); GET(font_size, g, "?setPixelSize@QFont@@QAAXH@Z");
  GET(measure, g, "??0QFontMetrics@@QAA@ABVQFont@@@Z"); GET(measure_end, g, "??1QFontMetrics@@QAA@XZ"); GET(cut, g, "?elidedText@QFontMetrics@@QBA?AVQString@@ABV2@W4TextElideMode@Qt@@HH@Z");
  GET(colour, g, "??0QColor@@QAA@W4GlobalColor@Qt@@@Z");
  GET(painter, g, "??0QPainter@@QAA@PAVQPaintDevice@@@Z"); GET(painter_end, g, "??1QPainter@@QAA@XZ"); GET(set_font, g, "?setFont@QPainter@@QAAXABVQFont@@@Z");
  GET(set_pen, g, "?setPen@QPainter@@QAAXABVQColor@@@Z"); GET(draw, g, "?drawText@QPainter@@QAAXHHABVQString@@@Z");
#undef GET
  is = all ? 1 : -1; cannot = !all;
  if (!all) LOG("[words] the unit's Qt cannot draw them");
  return all;
}

static int paint(slot *s)
{
  static object name, text, cut, image, font, measure, pen, painter;     /* one thread only */
  static int proven;                                   /* a line has been drawn in this run */
  if (!ready()) return 0;
  if (!proven) mark(1);
  q.image(&image, WORDS_W * LARGER, WORDS_H * LARGER, 6);               /* ARGB32_Premultiplied */
  q.fill(&image, 0);
  q.string(&name, "VolvoSansGlobal Medium", -1);       /* the unit's Qt gives it to every app; elsewhere Qt takes another */
  q.string(&text, s->text, -1);
  q.font(&font, &name, -1, -1, 0); q.font_size(&font, s->size * LARGER);
  q.measure(&measure, &font); q.cut(&measure, &cut, &text, 1, s->wide * LARGER, 0);      /* three dots at the end, wherever that is in this writing */
  q.colour(&pen, 3);                                   /* white */
  q.painter(&painter, &image);
  q.set_font(&painter, &font); q.set_pen(&painter, &pen); q.draw(&painter, 0, s->stands * LARGER, &cut);
  q.painter_end(&painter);
  const u8 *from = q.bits(&image);
  int next = !s->last, row = q.row(&image), ok = from && row >= WORDS_W * LARGER * 4;
  if (ok) for (int y = 0; y < WORDS_H; y++, from += row * LARGER) for (int x = 0; x < WORDS_W; x++) {
    u32 sum = 0;
    for (int k = 0; k < LARGER * LARGER; k++) sum += from[k / LARGER * row + (x * LARGER + k % LARGER) * 4 + 3];
    s->shade[next][y][x] = (u8)(sum / (LARGER * LARGER));
  }
  q.measure_end(&measure); q.font_end(&font); q.string_end(&cut); q.string_end(&text); q.string_end(&name); q.image_end(&image);
  if (!proven) { proven = 1; mark(0); LOG("[words] the unit's Qt draws writing that our letters lack"); }
  if (ok) { fmt(s->of[next], sizeof s->of[next], "%s", s->text); __sync_synchronize(); s->last = next; }
  return ok;
}

void words_beat(void)
{
  for (int i = 0; i < 4; i++) {
    slot *s = &slots[i];
    if (s->state != WORDS_SOON) continue;
    __sync_synchronize();
    int ok = paint(s);
    __sync_synchronize();
    s->state = ok ? WORDS_DONE : WORDS_NEVER;
    return;                                            /* one at a time: this thread draws the phone's picture too */
  }
}

int words_ask(int line, const char *text, int size, int stands, int wide)
{
  slot *s = &slots[line];
  if (cannot) return WORDS_NEVER;
  if (wide > WORDS_W) wide = WORDS_W;
  int state = s->state;
  __sync_synchronize();
  if (state == WORDS_SOON) return state;               /* it may be read right now. Another text comes after it */
  if (state && s->size == size && s->stands == stands && s->wide == wide && str_eq(s->text, text)) return state;
  fmt(s->text, sizeof s->text, "%s", text); s->size = size; s->stands = stands; s->wide = wide;
  __sync_synchronize();
  s->state = WORDS_SOON;
  return WORDS_SOON;
}
const u8 *words_shade(int line, const char **of)
{
  int k = slots[line].last;
  __sync_synchronize();
  *of = slots[line].of[k];
  return slots[line].shade[k][0];
}
