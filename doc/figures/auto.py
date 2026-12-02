# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The search of auto on a small goal."""

from svg import Figure, LARGE, BLUE, GREEN, GRAY, GREY, RED

FAIL = ("#fbe3e3", "#d62728")


def main():
    f = Figure(940, 380, LARGE)
    f.text(20, 26, "f a -> b,  g b -> c  |-  a -> c", 10.5, anchor="start", mono=True)
    f.box(30, 50, 160, 44, BLUE, "|- a -> c", 10, mono=True)
    f.box(260, 50, 160, 44, BLUE, "x a  |- c", 10, mono=True)
    f.arrow(190, 72, 258, 72)
    f.text(224, 64, "intro", 9, mono=True)
    # Depth 2.
    f.box(260, 140, 160, 40, FAIL, "assumption, rfl, …", 9)
    f.box(470, 140, 150, 40, FAIL, "omega", 9, mono=True)
    f.box(670, 140, 150, 44, BLUE, "|- b", 10, mono=True)
    f.arrow(340, 94, 340, 138)
    f.arrow(380, 94, 545, 138)
    f.arrow(410, 94, 745, 138)
    f.text(600, 112, "apply g", 9, mono=True)
    # Depth 3.
    f.box(560, 240, 150, 40, FAIL, "apply g: c ≠ b", 9)
    f.box(760, 240, 150, 44, BLUE, "|- a", 10, mono=True)
    f.arrow(720, 184, 640, 238)
    f.arrow(770, 184, 835, 238)
    f.text(812, 204, "apply f", 9, anchor="start", mono=True)
    f.box(760, 320, 150, 40, GREEN, "assumption: x", 9.5)
    f.arrow(835, 284, 835, 318)
    f.text(20, 230, "depth first, to depth 5;", 9.5, anchor="start", fill=GREY)
    f.text(20, 250, "failed steps are undone", 9.5, anchor="start", fill=GREY)
    f.text(20, 270, "by attempt", 9.5, anchor="start", fill=GREY)
    f.text(20, 330, "proof: λ(x). g(f(x))", 10, anchor="start", mono=True)
    f.write()


main()
