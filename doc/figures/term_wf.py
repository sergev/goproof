# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""Well-founded recursion: the measure decreases at every call."""

from svg import Figure, LARGE, BLUE, GREEN, GREY, RED


def main():
    f = Figure(940, 330, LARGE)
    calls = [("gcd(48, 18)", 18), ("gcd(18, 12)", 12), ("gcd(12, 6)", 6), ("gcd(6, 0)", 0)]
    w, gap = 180, 46
    for i, (c, m) in enumerate(calls):
        x = 10 + i * (w + gap)
        f.box(x, 20, w, 38, BLUE, c, 9.5, mono=True)
        if i:
            f.arrow(x - gap + 4, 39, x - 4, 39)
    f.text(10 + 3 * (w + gap) + w / 2, 86, "b == 0: result 6", 8.5, fill=GREY)
    # Number line of the measure b.
    y = 200
    x0, x1 = 40, 900
    f.line(x0, y, x1, y, stroke=GREY)
    def px(v):
        return x1 - (x1 - x0) * v / 20
    for v in range(0, 21, 2):
        f.line(px(v), y - 4, px(v), y + 4, stroke=GREY)
        f.text(px(v), y + 24, str(v), 8, fill=GREY)
    for i, (c, m) in enumerate(calls):
        cx = 10 + i * (w + gap) + w / 2
        f.line(cx, 60, px(m), y - 8, stroke=GREEN[1], dash="3 3")
        f.box(px(m) - 14, y - 36, 28, 24, GREEN, None)
        f.text(px(m), y - 18, str(m), 8.5)
    f.text(470, 260, "measure b, a Nat, ordered by <", 9, fill=GREY)
    f.text(470, 290, "obligation at each call:  a % b < b,  given  !(b == 0)", 9, mono=True)
    f.text(470, 318, "No chain of < on Nat goes down forever, so the recursion ends.", 9, fill=GREY)
    f.write()


main()
