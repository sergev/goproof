# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""How a package goes through Check."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, PURPLE, GRAY, GREY


def main():
    f = Figure(940, 330, LARGE)
    f.box(20, 30, 140, 60, GRAY, "AST\nof the files", 10.5)
    steps = [(200, "collect\nobjects"), (350, "imports,\nlook-alikes"), (500, "order\ngroups")]
    for x, s in steps:
        f.box(x, 30, 120, 60, BLUE, s, 10.5)
    f.arrow(160, 60, 198, 60)
    f.arrow(320, 60, 348, 60)
    f.arrow(470, 60, 498, 60)
    f.box(660, 20, 260, 160, YELLOW, None)
    f.text(790, 42, "for each group", 10.5, weight="bold")
    for i, s in enumerate(["classify", "elabGroup → kernel Add", "registerSimps"]):
        f.box(680, 55 + i * 40, 220, 32, BLUE, s, 10)
    f.arrow(620, 60, 658, 60)
    f.box(660, 220, 120, 60, BLUE, "overlaps,\ndirectives", 10.5)
    f.box(800, 220, 120, 60, BLUE, "unused\nimports", 10.5)
    f.arrow(720, 180, 720, 218)
    f.arrow(780, 250, 798, 250)
    f.box(240, 220, 320, 60, GREEN, "Package + env declarations\n+ diagnostics + output", 10.5)
    f.arrow(658, 250, 562, 250)
    f.text(130, 140, "a group that uses a failed", 9.5, fill=GREY)
    f.text(130, 160, "declaration is skipped", 9.5, fill=GREY)
    f.write()


main()
