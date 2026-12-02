# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The steps of checking a declaration in the kernel."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GRAY, GREY, RED


def main():
    f = Figure(940, 300, LARGE)
    f.box(20, 40, 150, 70, GRAY, "Add call\nname, levels,\ntype, value", 10)
    f.box(210, 40, 170, 70, BLUE, "checkHeader\nnew name, closed,\ntype is a Sort", 10)
    f.box(420, 40, 150, 70, BLUE, "infer(value)\nchecks subterms", 10)
    f.box(610, 40, 150, 70, BLUE, "isDefEq\ninferred, declared", 10)
    f.box(800, 40, 120, 70, GREEN, "add Decl,\nrecord", 10)
    for x in (170, 380, 570, 760):
        f.arrow(x, 75, x + 38, 75)
    f.box(420, 170, 340, 90, YELLOW, None)
    f.lines(590, 195, ["whnfCore: β ζ ι, projections", "whnf: + δ, Nat literals",
                       "isDefEq: quick, proof irrelevance, lazy δ, η"], 9.5)
    f.line(495, 110, 495, 168, dash="4,3")
    f.line(685, 110, 685, 168, dash="4,3")
    f.text(95, 160, "any failure:", 9.5, fill=RED)
    f.text(95, 180, "panic(*Error),", 9.5, fill=RED)
    f.text(95, 200, "caught and returned;", 9.5, fill=RED)
    f.text(95, 220, "env unchanged", 9.5, fill=RED)
    f.write()


main()
