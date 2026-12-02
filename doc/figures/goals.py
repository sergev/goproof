# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""Goals before and after constructor and cases."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GREY


def goal(f, x, y, w, hyps, target, colour):
    h = 30 + 20 * len(hyps)
    f.box(x, y, w, h, colour)
    for i, s in enumerate(hyps):
        f.text(x + 12, y + 22 + 20 * i, s, 10, anchor="start", mono=True)
    f.text(x + 12, y + 22 + 20 * len(hyps), "|- " + target, 10, anchor="start", mono=True)
    return h


def main():
    f = Figure(940, 360, LARGE)
    # constructor
    f.text(20, 24, "constructor", 11, anchor="start", weight="bold")
    goal(f, 20, 40, 190, ["ha a", "hb b"], "a && b", BLUE)
    f.arrow(215, 80, 255, 80)
    goal(f, 260, 10, 170, ["ha a", "hb b"], "a", GREEN)
    goal(f, 260, 90, 170, ["ha a", "hb b"], "b", YELLOW)
    f.text(345, 180, "two goals; the first is the main one", 9.5, fill=GREY)
    # cases
    f.text(480, 24, "cases h", 11, anchor="start", weight="bold")
    goal(f, 480, 40, 200, ["h a || b"], "b || a", BLUE)
    f.arrow(685, 70, 725, 40)
    f.arrow(685, 70, 725, 120)
    goal(f, 730, 10, 190, ["ha a"], "b || a", GREEN)
    f.text(825, 78, "case Inl(ha)", 9.5, fill=GREY)
    goal(f, 730, 100, 190, ["hb b"], "b || a", YELLOW)
    f.text(825, 168, "case Inr(hb)", 9.5, fill=GREY)
    # induction
    f.text(20, 234, "induction n", 11, anchor="start", weight="bold")
    goal(f, 20, 250, 190, ["n Nat"], "0 + n == n", BLUE)
    f.arrow(215, 280, 255, 265)
    f.arrow(215, 280, 255, 315)
    goal(f, 260, 230, 220, [], "0 + 0 == 0", GREEN)
    goal(f, 260, 280, 300, ["k Nat", "ih 0 + k == k"], "0 + (k + 1) == k + 1", YELLOW)
    f.text(580, 320, "ih: the induction hypothesis", 9.5, anchor="start", fill=GREY)
    f.write()


main()
