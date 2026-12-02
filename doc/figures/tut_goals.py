# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The goals of DoubleAdd, tactic by tactic."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GREY


def goal(f, x, y, w, hyps, target, colour):
    h = 30 + 20 * len(hyps)
    f.box(x, y, w, h, colour)
    for i, s in enumerate(hyps):
        f.text(x + 12, y + 22 + 20 * i, s, 10, anchor="start", mono=True)
    f.text(x + 12, y + 22 + 20 * len(hyps), "|- " + target, 10, anchor="start", mono=True)
    return h


def step(f, x, y1, y2, label):
    f.arrow(x, y1, x, y2)
    f.text(x + 10, (y1 + y2) / 2 + 6, label, 10, anchor="start", weight="bold", mono=True)


def done(f, x, y):
    f.text(x, y, "no goals left", 10, fill=GREY)


def main():
    f = Figure(940, 500, LARGE)
    goal(f, 20, 10, 330, ["n Nat"], "double(n) == n + n", BLUE)
    f.arrow(185, 60, 185, 120)
    f.arrow(185, 90, 640, 90)
    f.arrow(640, 90, 640, 120)
    f.text(200, 82, "induction n", 10, anchor="start", weight="bold", mono=True)
    # Base case.
    f.text(20, 115, "case Zero", 9.5, anchor="start", fill=GREY)
    goal(f, 20, 122, 340, [], "double(Zero) == Zero + Zero", GREEN)
    step(f, 185, 152, 202, "rfl")
    done(f, 185, 222)
    # Step.
    f.text(380, 115, "case Succ(k, ih)", 9.5, anchor="start", fill=GREY)
    goal(f, 380, 122, 540, ["k Nat", "ih double(k) == k + k"], "double(Succ(k)) == Succ(k) + Succ(k)", YELLOW)
    step(f, 640, 192, 237, "show")
    goal(f, 380, 240, 540, [], "Succ(Succ(double(k))) == Succ(k) + Succ(k)", YELLOW)
    step(f, 640, 270, 315, "rewrite ih")
    goal(f, 380, 318, 540, [], "Succ(Succ(k + k)) == Succ(k) + Succ(k)", YELLOW)
    step(f, 640, 348, 393, "omega")
    done(f, 640, 413)
    f.text(380, 450, "k and ih stay available after each step;", 9.5, anchor="start", fill=GREY)
    f.text(380, 475, "only the target after |- changes.", 9.5, anchor="start", fill=GREY)
    f.write()


main()
