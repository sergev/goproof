# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""Inductive families: Vec[A](n) and Even(n), one type for each index."""

from svg import Figure, LARGE, BLUE, GREEN, GRAY, GREY, INK


def main():
    f = Figure(940, 470, LARGE)
    # Vec[A](n): parameter A fixed, index n varies.
    f.text(10, 26, "Vec[A](n): the parameter A is fixed, the index n varies", 9.5, anchor="start", weight="bold")
    cols = [("Vec[A](0)", ["Nil"]), ("Vec[A](1)", ["Cons(a, Nil)"]),
            ("Vec[A](2)", ["Cons(a,", " Cons(b, Nil))"])]
    xs = [10, 250, 510]
    for x, (name, vals) in zip(xs, cols):
        f.box(x, 44, 200, 34, BLUE, name, 9.5, mono=True)
        f.rect(x, 82, 200, 74, fill="none", stroke=BLUE[1], width=1, dash="4 3", rx=3)
        f.lines(x + 12, 110, vals, 9, anchor="start", mono=True)
    f.text(800, 66, "…", 12)
    for a, b in ((210, 250), (450, 510), (710, 770)):
        f.arrow(a + 4, 120, b - 4, 120)
        f.text((a + b) / 2, 112, "Cons", 8, fill=GREY, mono=True)
    f.text(10, 186, "Nil builds index 0; Cons(x, xs) with xs at index n builds index n + 1.",
           9, anchor="start", fill=GREY)
    # Even(n): an inductive predicate, empty at odd n.
    f.text(10, 246, "Even(n): an inductive predicate; a value is a proof", 9.5, anchor="start", weight="bold")
    proofs = ["Zero", None, "Step(Zero)", None, "Step(Step(Zero))"]
    w, gap = 170, 18
    for i, p in enumerate(proofs):
        x = 10 + i * (w + gap)
        colour = GREEN if p else GRAY
        f.box(x, 266, w, 34, colour, f"Even({i})", 9.5, mono=True)
        f.rect(x, 304, w, 54, fill="none", stroke=colour[1], width=1, dash="4 3", rx=3)
        if p:
            f.text(x + w / 2, 337, p, 8.5 if len(p) > 12 else 9, mono=True)
        else:
            f.text(x + w / 2, 337, "no proof", 9, fill=GREY, italic=True)
    for i in (0, 2):
        a = 10 + i * (w + gap) + w / 2
        b = 10 + (i + 2) * (w + gap) + w / 2
        f.curve(a, 360, a + 40, 410, b - 40, 410, b, 360)
        f.text((a + b) / 2, 410, "Step", 8, fill=GREY, mono=True)
    f.text(10, 450, "Odd indices have no constructor, so a proof of Even(1) is impossible: cases on it leaves no goals.",
           9, anchor="start", fill=GREY)
    f.write()


main()
