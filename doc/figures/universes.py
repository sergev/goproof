# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The universes: each is a term of the next, and Prop is impredicative."""

from svg import Figure, LARGE, BLUE, GREEN, PURPLE, GRAY, GREY


def main():
    f = Figure(940, 360, LARGE)
    rows = [
        (240, GREEN, "Prop = Sort(0)", "2 + 2 == 4,   forall(n Nat) n + 0 == n", "propositions"),
        (160, BLUE, "Type = Sort(1)", "Nat,   List[Nat],   Nat -> Prop", "ordinary types"),
        (80, BLUE, "Type(1) = Sort(2)", "Type,   Prop,   func(A Type) Type", "types of types"),
        (0, GRAY, "…", "", ""),
    ]
    for y, colour, name, members, what in rows:
        f.box(330, y + 10, 230, 54, colour, name, 11, mono=True)
        if members:
            f.text(310, y + 43, members, 9.5, anchor="end", mono=True)
            f.text(580, y + 43, what, 9.5, anchor="start", fill=GREY)
    for y in (90, 170, 250):
        f.arrow(445, y, 445, y - 24)
    f.text(460, 345, "each Sort(u) has type Sort(u + 1)", 9.5, anchor="start", fill=GREY)
    f.text(20, 345, "Sort(u): any of them, Prop included", 9.5, anchor="start", fill=GREY)
    f.write()


main()
