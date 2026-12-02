# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The path of a declaration through the checker; only the kernel is trusted."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GRAY, GREY, RED


def main():
    f = Figure(940, 330, LARGE)
    f.box(20, 60, 110, 60, GRAY, "source\n.gp files", 10.5)
    f.box(170, 60, 140, 60, BLUE, "syntax\nscanner, parser", 10.5)
    f.box(350, 40, 200, 100, BLUE, "elab\nelaborator, instances,\nrecursion, tactics", 10.5)
    f.box(620, 60, 120, 60, GREEN, "kernel", 12, weight="bold")
    f.box(790, 60, 130, 60, GREEN, "environment", 10.5)
    f.arrow(130, 90, 168, 90)
    f.arrow(310, 90, 348, 90)
    f.arrow(550, 90, 618, 90)
    f.text(577, 80, "core", 9.5, fill=GREY)
    f.arrow(740, 90, 788, 90)
    f.text(329, 80, "AST", 9.5, fill=GREY)
    # The trust boundary.
    f.rect(605, 10, 325, 140, stroke=RED, width=1.5, dash="6,4", rx=6)
    f.text(767, 40, "trusted: checks every declaration", 10, fill=RED)
    # The cache.
    f.box(350, 220, 200, 60, YELLOW, "cache\n.gpo entries", 10.5)
    f.curve(855, 120, 855, 250, 700, 250, 552, 250, dash="5,4")
    f.text(700, 240, "store", 9.5, fill=GREY)
    f.curve(550, 230, 600, 200, 650, 170, 670, 122)
    f.text(640, 205, "replay", 9.5, fill=GREY, anchor="start")
    f.text(450, 305, "untrusted: a bad entry is rejected and elaborated again", 9.5, fill=GREY)
    f.write()


main()
