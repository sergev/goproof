# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The kernel, the elaborator, and the cache."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GRAY, GREY, RED


def main():
    f = Figure(940, 360, LARGE)
    f.box(20, 30, 230, 210, BLUE, None)
    f.text(135, 55, "elab", 12, weight="bold")
    f.lines(135, 85, ["elaborator, tactics,", "unification,", "instances, recursion"], 9.5)
    f.text(135, 160, "metavariables are", 9.5, fill=GREY)
    f.text(135, 180, "free variables it owns", 9.5, fill=GREY)
    # Kernel.
    f.rect(470, 20, 450, 230, stroke=RED, width=1.5, dash="6,4", rx=6)
    f.text(695, 42, "kernel (trusted)", 10, fill=RED)
    f.box(500, 60, 180, 70, GREEN, "Env\ndeclarations", 10.5)
    f.box(720, 60, 180, 70, GREEN, "records\nAdd arguments", 10.5)
    f.box(500, 160, 180, 70, GREEN, "TypeChecker\nopen terms", 10.5)
    f.arrow(680, 95, 718, 95)
    # Arrows.
    f.arrow(250, 70, 498, 70)
    f.text(375, 62, "Add*(closed terms)", 9.5)
    f.arrow(498, 100, 250, 100)
    f.text(375, 118, "nil or *Error; Lookup", 9.5, fill=GREY)
    f.arrow(250, 180, 498, 180)
    f.text(375, 172, "Infer, WHNF, IsDefEq, Reduce", 9.5)
    f.arrow(498, 210, 250, 210)
    f.text(375, 228, "answers; env unchanged", 9.5, fill=GREY)
    # Cache.
    f.box(620, 290, 180, 54, YELLOW, "cache  .gpo", 10.5)
    f.curve(810, 130, 840, 210, 830, 280, 802, 305)
    f.text(850, 280, "store", 9.5, fill=GREY, anchor="start")
    f.curve(640, 290, 600, 270, 590, 250, 590, 232)
    f.text(520, 278, "Replay", 9.5, fill=GREY)
    f.box(20, 290, 230, 54, GRAY, "goproof check", 10.5)
    f.arrow(135, 290, 135, 242)
    f.arrow(250, 317, 618, 317)
    f.text(430, 309, "Load, then Replay or elaborate", 9.5, fill=GREY)
    f.write()


main()
