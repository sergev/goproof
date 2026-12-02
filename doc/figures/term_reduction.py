# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""A term reduced step by step, each step labelled by its rule."""

from svg import Figure, LARGE, BLUE, GREEN, GREY


def main():
    steps = [
        ("(func(x Nat) { y := x + 1; isZero(y) })(2)", None),
        ("y := 2 + 1; isZero(y)", "β  substitute 2 for x"),
        ("isZero(2 + 1)", "ζ  substitute the value of y"),
        ("Nat.Rec(true, func(k, ih) { false }, 2 + 1)", "δ  unfold isZero (simplified)"),
        ("Nat.Rec(true, func(k, ih) { false }, Succ(2))", "literal  2 + 1 is 3, which is Succ(2)"),
        ("(func(k, ih) { false })(2, Nat.Rec(…, 2))", "ι  the Succ case of the eliminator"),
        ("false", "β  the result: a constructor"),
    ]
    top, step = 20, 62
    f = Figure(940, top + step * (len(steps) - 1) + 60, LARGE)
    for i, (term, rule) in enumerate(steps):
        y = top + i * step
        colour = GREEN if i == len(steps) - 1 else BLUE
        f.box(10, y, 540, 36, colour, term, 9, mono=True)
        if rule:
            f.arrow(280, y - 24, 280, y - 2)
            f.text(300, y - 8, rule, 9, anchor="start", fill=GREY)
    y = top + step * (len(steps) - 1)
    f.text(580, 40, "Each step rewrites the head", 9, anchor="start", fill=GREY)
    f.text(580, 62, "of the term. The kernel stops", 9, anchor="start", fill=GREY)
    f.text(580, 84, "at weak head normal form:", 9, anchor="start", fill=GREY)
    f.text(580, 106, "here, the constructor false.", 9, anchor="start", fill=GREY)
    f.text(580, y + 24, "normal form", 9, anchor="start", fill=GREY)
    f.write()


main()
