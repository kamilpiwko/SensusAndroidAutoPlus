/* signs.c - see signs.h. They are read from the unit's own file when they are wanted; none of it is in this app. An IHU 3.0 is left out: its file has not been seen.
 *
 * The file: eight words (32, a mark, 32, the size of the list, where the data begin, ...), the list with one word for each number, 0xFFFFFFFF or where its
 * picture is in the data, and there two halfwords, width and height, 01 48 00 00, and a byte for each point.
 * Which number is which arrow is what others have seen on their unit. So a turn to the left is only taken if it does lead to the left from where it
 * begins at the bottom, and the other way round; else ours is shown. */
#include "signs.h"

#define PLACE L"\\SD2\\APL\\RES\\Navi\\DIM_TBT\\IMAGE\\DIMTbT.symb"
static const u16 number[AA_SIGNS] = { 0, 1003, 1006, 1007, 1011, 1010, 1001, 1002, 1008, 1009, 1004, 1005, 0 /* merging, and roundabouts: ours */, 0, 0, 1019, 1012 };

static int part(HANDLE h, u32 at, void *to, u32 n)
{
  DWORD got = 0;
  return SetFilePointer(h, (LONG)at, 0, 0) == at && ReadFile(h, to, n, &got, 0) && got == n;
}

static int leads(const u8 *p, int w, int h)            /* -1 to the left of its lower end, 1 to the right, 0 neither */
{
  u32 sum = 0, all = 0, foot = 0, foot_all = 0;
  for (int y = h - 1; y >= 0; y--) {
    u32 row = 0, row_all = 0;
    for (int x = 0; x < w; x++) { row += p[y * w + x] * (u32)x; row_all += p[y * w + x]; }
    if (foot_all < 255 * 2) { foot += row; foot_all += row_all; }
    sum += row; all += row_all;
  }
  if (!all || !foot_all) return 0;
  int off = (int)(sum / all) - (int)(foot / foot_all);
  return off * 20 < -w ? -1 : off * 20 > w ? 1 : 0;
}

static int fetch(HANDLE f, u32 list, u32 data, u32 size, int sign, u8 *to)
{
  static u8 p[256 * 256];
  u32 at;
  u8 head[8];
  if (number[sign] * 4u + 4 > list || !part(f, 32 + number[sign] * 4u, &at, 4) || at == 0xFFFFFFFFu || at > size - data || 8u > size - data - at || !part(f, data + at, head, 8)) return 0;
  int w = head[0] | head[1] << 8, h = head[2] | head[3] << 8, most = w > h ? w : h;
  if (head[4] != 1 || head[5] != 0x48 || w < 8 || h < 8 || w > 256 || h > 256 || (u32)(w * h) > size - data - at - 8u || !part(f, data + at + 8, p, (u32)(w * h))) return 0;
  if (sign >= AA_SIGN_LEFT && sign <= AA_SIGN_U_RIGHT && leads(p, w, h) != (sign % 2 ? 1 : -1)) return 0;
  for (int y = 0; y < CAR_SIGN; y++) for (int x = 0; x < CAR_SIGN; x++) {      /* as large as it fits, in the middle; each point the mean of 16 */
    u32 sum = 0;
    for (int k = 0; k < 16; k++) {
      int sx = ((x * 8 + k % 4 * 2 + 1) * most - (most - w) * CAR_SIGN * 4) / (CAR_SIGN * 8), sy = ((y * 8 + k / 4 * 2 + 1) * most - (most - h) * CAR_SIGN * 4) / (CAR_SIGN * 8);
      if (sx >= 0 && sx < w && sy >= 0 && sy < h) sum += p[sy * w + sx];
    }
    to[y * CAR_SIGN + x] = (u8)(sum / 16);
  }
  return 1;
}

const u8 *car_sign(int sign)
{
  static u8 picture[AA_SIGNS][CAR_SIGN * CAR_SIGN], there[AA_SIGNS];
  static int looked;
  if (!looked) {
    looked = 1;
    u32 head[8] = { 0 }, n = 0;
    HANDLE f = old_unit() ? INVALID_HANDLE_VALUE : CreateFileW(PLACE, GENERIC_READ, FILE_SHARE_READ, 0, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, 0);
    if (f != INVALID_HANDLE_VALUE) {
      u32 size = GetFileSize(f, 0);
      if (size != 0xFFFFFFFFu && size >= 32 && part(f, 0, head, 32) && head[0] == 32 && head[2] == 32 && head[3] <= size - 32 && head[4] <= size && head[4] >= 32 + head[3])
        for (int i = 1; i < AA_SIGNS; i++) if (number[i]) n += there[i] = (u8)fetch(f, head[3], head[4], size, i, picture[i]);
      CloseHandle(f);
    }
    LOG("[cluster] the car's own arrows: %u of 13 can be used, ours for the rest", n);
  }
  return sign > 0 && sign < AA_SIGNS && there[sign] ? picture[sign] : 0;
}
