# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""How a switch on two lists compiles to a tree of CasesOn."""

from svg import Figure, LARGE, BLUE, GREEN, GREY


def main():
    f = Figure(940, 300, LARGE)
    src = ["switch xs, ys {",
           "case Nil, _:                ys",
           "case _, Nil:                xs",
           "case Cons(x, a), Cons(y, b): …",
           "}"]
    f.lines(20, 40, src, 9.5, anchor="start", mono=True)
    f.box(470, 20, 180, 44, BLUE, "List.CasesOn(xs)", 10, mono=True)
    f.box(380, 120, 110, 40, GREEN, "ys", 10, mono=True)
    f.box(600, 120, 180, 44, BLUE, "List.CasesOn(ys)", 10, mono=True)
    f.box(520, 230, 110, 40, GREEN, "xs", 10, mono=True)
    f.box(700, 230, 230, 40, GREEN, "Cons(x + y, zip(a, b))", 10, mono=True)
    f.arrow(530, 64, 450, 118)
    f.text(470, 92, "Nil", 9.5, fill=GREY, anchor="end", mono=True)
    f.arrow(590, 64, 680, 118)
    f.text(650, 92, "Cons(x, a)", 9.5, fill=GREY, anchor="start", mono=True)
    f.arrow(660, 164, 590, 228)
    f.text(610, 200, "Nil", 9.5, fill=GREY, anchor="end", mono=True)
    f.arrow(720, 164, 800, 228)
    f.text(775, 200, "Cons(y, b)", 9.5, fill=GREY, anchor="start", mono=True)
    f.text(20, 200, "The first column with a constructor", 9.5, anchor="start", fill=GREY)
    f.text(20, 220, "in the first row is split first.", 9.5, anchor="start", fill=GREY)
    f.text(20, 250, "Rows that a split leaves out are", 9.5, anchor="start", fill=GREY)
    f.text(20, 270, "dropped; a missing row is an error.", 9.5, anchor="start", fill=GREY)
    f.write()


main()
