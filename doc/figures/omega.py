# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""How omega proves a goal by reflection."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GRAY, GREY, RED


def main():
    f = Figure(940, 300, LARGE)
    f.box(20, 40, 170, 70, GRAY, "hypotheses\nand !target", 10.5)
    f.box(230, 40, 170, 70, BLUE, "reify\ninto Term", 10.5)
    f.box(440, 40, 200, 70, YELLOW, "Fourier–Motzkin\nin Go", 10.5)
    f.box(680, 40, 240, 70, YELLOW, "certificate\nsteps: Comb, Tight", 10.5)
    f.arrow(190, 75, 228, 75)
    f.arrow(400, 75, 438, 75)
    f.arrow(640, 75, 678, 75)
    f.box(230, 180, 260, 70, GREEN, "CheckSound(facts, cert)\nproves False", 10.5, mono=True)
    f.box(560, 180, 200, 70, GREEN, "kernel computes\nCheck(…) == true", 10.5)
    f.curve(800, 110, 800, 150, 560, 150, 430, 178)
    f.arrow(558, 215, 492, 215)
    f.box(20, 180, 170, 70, GRAY, "the goal,\nby contradiction", 10.5)
    f.arrow(228, 215, 192, 215)
    f.rect(220, 165, 555, 100, stroke=RED, width=1.2, dash="6,4", rx=6)
    f.text(497, 285, "only this part is checked by the kernel; the search is untrusted", 9.5, fill=RED)
    f.write()


main()
