# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""Induction on Nat and on Expr."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GREY


def main():
    f = Figure(940, 300, LARGE)
    # Nat: a chain.
    f.text(20, 26, "induction on Nat", 11, anchor="start", weight="bold")
    xs = [40, 130, 220, 310]
    for i, x in enumerate(xs):
        f.box(x, 50, 60, 40, GREEN if i == 0 else BLUE, str(i), 12, mono=True)
        if i:
            f.arrow(xs[i - 1] + 60, 70, x - 2, 70)
    f.text(390, 76, "...", 12)
    f.text(70, 115, "base case", 9.5, fill=GREY)
    f.text(220, 115, "each step: from k to k + 1", 9.5, fill=GREY)
    # Expr: a tree.
    f.text(480, 26, "induction on Expr", 11, anchor="start", weight="bold")
    f.box(650, 50, 110, 40, BLUE, "Plus(a, b)", 11, mono=True)
    for cx, name, ih in [(560, "a", "iha"), (850, "b", "ihb")]:
        f.polygon([(cx, 140), (cx - 60, 230), (cx + 60, 230)], fill=YELLOW[0], stroke=YELLOW[1], width=1.2)
        f.text(cx, 205, name, 12, mono=True)
        f.text(cx, 260, ih + ": holds for " + name, 9.5, fill=GREY)
        f.arrow(cx, 138, 705 + (cx - 705) * 0.25, 92)
    f.text(705, 120, "holds for Plus(a, b)", 9.5, fill=GREY)
    f.text(20, 180, "Leaves (Num, Var) are base", 9.5, anchor="start", fill=GREY)
    f.text(20, 205, "cases; Plus and Times are", 9.5, anchor="start", fill=GREY)
    f.text(20, 230, "steps, with one hypothesis", 9.5, anchor="start", fill=GREY)
    f.text(20, 255, "per subtree.", 9.5, anchor="start", fill=GREY)
    f.write()


main()
