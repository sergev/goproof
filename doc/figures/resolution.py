# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The order of candidates in instance resolution."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, PURPLE, GRAY, GREY


def main():
    f = Figure(940, 260, LARGE)
    f.box(20, 90, 150, 60, GRAY, "goal\nMonoid[List[Nat]]", 10)
    stages = [
        (BLUE, "1. priority", "@priority(n),", "higher first"),
        (PURPLE, "2. declared", "declared before derived", "by embedding"),
        (GREEN, "3. specificity", "Monoid[List[Nat]] before", "[A] Monoid[List[A]]"),
        (YELLOW, "4. downstream", "this package before", "the packages it imports"),
    ]
    x = 200
    for colour, name, l1, l2 in stages:
        f.box(x, 90, 165, 60, colour, name, 11, weight="bold")
        f.text(x + 82, 175, l1, 9, fill=GREY)
        f.text(x + 82, 192, l2, 9, fill=GREY)
        f.arrow(x - 28, 120, x - 2, 120)
        x += 185
    f.text(470, 40, "candidates: locals in scope, then instances of this package and its imports,", 9.5)
    f.text(470, 60, "and the instances they provide through embedded interfaces", 9.5)
    f.text(470, 240, "the first matching candidate is tried; its instance parameters are resolved recursively", 9.5, fill=GREY)
    f.write()


main()
