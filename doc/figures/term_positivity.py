# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""Where an inductive type may occur in its own constructors."""

from svg import Figure, LARGE, GREEN, LIGHT, RED, GREY

PINK = ("#f8cecc", "#b85450")


def main():
    rows = [
        (True, "Node(left T, right T)", "T itself: the usual recursive field"),
        (True, "Lim(f func(Nat) T)", "T right of the arrow: strictly positive"),
        (True, "Node(children List[T])", "nested: becomes an auxiliary type T.List"),
        (False, "Bad(f func(T) Nat)", "T left of an arrow: negative"),
        (False, "Bad(f func(func(T) Nat) Nat)", "left of two arrows: positive, not strictly"),
    ]
    top, step = 20, 48
    f = Figure(940, top + step * len(rows) + 10, LARGE)
    for i, (ok, ctor, why) in enumerate(rows):
        y = top + i * step
        colour = GREEN if ok else PINK
        f.box(10, y, 40, 36, colour, "✓" if ok else "✗", 11, weight="bold")
        f.rect(60, y, 870, 36, fill=LIGHT, stroke="none", rx=3)
        f.text(70, y + 24, ctor, 9.5, anchor="start", mono=True)
        f.text(500, y + 24, why, 9, anchor="start", fill=GREY if ok else RED)
    f.write()


main()
