# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""A goal is a metavariable; intro assigns it by a delayed λ."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GRAY, GREY


def main():
    f = Figure(940, 300, LARGE)
    f.box(20, 40, 250, 70, BLUE, "?g : a && b -> b && a\ncontext: a, b", 10, mono=True)
    f.text(145, 30, "theorem body: one goal", 9.5, fill=GREY)
    f.arrow(272, 75, 338, 75)
    f.text(305, 65, "intro h", 9.5, mono=True)
    f.box(340, 40, 260, 70, BLUE, "?g2 : b && a\ncontext: a, b, h", 10, mono=True)
    f.arrow(602, 75, 668, 75)
    f.text(635, 65, "exact …", 9.5, mono=True)
    f.box(670, 40, 250, 70, GREEN, "?g2 := {h.right, h.left}", 10, mono=True)
    f.box(20, 180, 580, 70, YELLOW, "?g := λ(h). ?g2      delayed: made once ?g2 is complete", 10, mono=True)
    f.curve(145, 112, 145, 150, 160, 160, 160, 178)
    f.curve(795, 112, 795, 210, 700, 215, 602, 215)
    f.text(310, 280, "when no goals are left, ?g instantiated is the proof", 9.5, fill=GREY)
    f.write()


main()
