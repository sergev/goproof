# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""Bound and free variables, a closed term, and de Bruijn indices."""

from svg import Figure, LARGE, RED, GREY, INK

CW = 0.602 * 11 * LARGE  # advance of a mono character at size 11


def at(x0, i):
    """The centre of character i of a mono text starting at x0."""
    return x0 + (i + 0.5) * CW


def main():
    f = Figure(940, 400, LARGE)
    x0 = 20
    # Row 1: x bound, y free.
    s = "func(x Nat) { x + y }"
    y = 80
    f.text(x0, y, s, 11, anchor="start", mono=True)
    bx, ux, fy = at(x0, 5), at(x0, 14), at(x0, 18)
    f.curve(ux, y - 22, ux - 30, y - 60, bx + 30, y - 60, bx, y - 22)
    f.text((bx + ux) / 2, y - 52, "bound", 9, fill=GREY)
    f.arrow(fy, y + 8, fy, y + 34, stroke=RED)
    f.text(fy, y + 52, "free: from the context", 9, fill=RED)
    f.text(560, y, "x is bound by func(x Nat)", 9.5, anchor="start", fill=GREY)
    f.text(560, y + 24, "y is free in this term", 9.5, anchor="start", fill=GREY)
    # Row 2: closed term.
    s = "func(y Nat) { func(x Nat) { x + y } }"
    y = 210
    f.text(x0, y, s, 11, anchor="start", mono=True)
    by, bx, ux, uy = at(x0, 5), at(x0, 19), at(x0, 28), at(x0, 32)
    f.curve(ux, y - 22, ux - 25, y - 50, bx + 25, y - 50, bx, y - 22)
    f.curve(uy, y - 22, uy - 40, y - 75, by + 40, y - 75, by, y - 22)
    f.text(640, y, "closed: no free variables", 9.5, anchor="start", fill=GREY)
    # Row 3: de Bruijn indices.
    s = "λ(y : Nat). λ(x : Nat). #0 + #1"
    y = 330
    f.text(x0, y, s, 11, anchor="start", mono=True)
    f.text(x0, y + 40, "In the kernel, a bound variable is the number of binders between it and its own:",
           9, anchor="start", fill=GREY)
    f.text(x0, y + 60, "#0 is x, the nearest; #1 is y. Names are kept only for display.",
           9, anchor="start", fill=GREY)
    f.line(10, 140 + 2, 930, 140 + 2, stroke=GREY, width=0.5, dash="4 4")
    f.line(10, 262, 930, 262, stroke=GREY, width=0.5, dash="4 4")
    f.write()


main()
