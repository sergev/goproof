# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""From a source file to a checked proof, for the tutorial."""

from svg import Figure, LARGE, BLUE, GREEN, GRAY, GREY, RED, ORANGE


def main():
    f = Figure(940, 305, LARGE)
    f.box(20, 50, 150, 70, GRAY, "you write\nfirst.gp", 10.5)
    f.box(230, 50, 210, 70, BLUE, "elaborator\nnames, types, tactics", 10.5)
    f.box(500, 50, 170, 70, GREEN, "kernel\nchecks it all", 10.5, weight="bold")
    f.box(740, 20, 180, 50, GREEN, "checked", 10.5)
    f.box(740, 170, 180, 50, ORANGE, "errors, goals", 10.5)
    f.arrow(170, 85, 228, 85)
    f.text(200, 75, "check", 9, fill=GREY)
    f.arrow(440, 85, 498, 85)
    f.text(469, 75, "core", 9, fill=GREY)
    f.arrow(670, 75, 738, 45)
    f.arrow(400, 120, 738, 190)
    f.arrow(640, 120, 740, 175)
    f.curve(830, 220, 830, 285, 95, 285, 95, 122, dash="5,4")
    f.text(460, 292, "fix and check again", 9.5, fill=GREY)
    f.rect(488, 10, 194, 135, stroke=RED, width=1.5, dash="6,4", rx=6)
    f.text(585, 34, "trusted", 9, fill=RED)
    f.write()


main()
