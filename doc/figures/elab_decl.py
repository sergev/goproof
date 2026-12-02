# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The life of a function or theorem in the elaborator."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, PURPLE, GRAY, GREY, RED


def main():
    f = Figure(940, 330, LARGE)
    row = [
        (20, BLUE, "signature\nparameters, result"),
        (200, BLUE, "body\nblock or tactics"),
        (380, YELLOW, "finish\ninstances, constraints"),
        (560, PURPLE, "compile recursion\nBRecOn or Fix"),
        (740, GREEN, "kernel Add\nthen equations"),
    ]
    for x, c, s in row:
        f.box(x, 40, 160, 70, c, s, 10)
    for x in (180, 360, 540, 720):
        f.arrow(x, 75, x + 18, 75)
    f.text(290, 150, "terms with metavariables", 9.5, fill=GREY)
    f.line(30, 130, 540, 130, stroke=GREY, dash="4,3")
    f.text(730, 150, "closed core terms", 9.5, fill=GREY)
    f.line(560, 130, 900, 130, stroke=GREY, dash="4,3")
    f.box(200, 190, 340, 100, GRAY, None)
    f.lines(370, 215, ["check / elab / typ: expected types flow down",
                       "unify: assign metavariables, or postpone",
                       "resolve: instance problems",
                       "pending: wait for the expected type"], 9.5)
    f.line(250, 110, 250, 188, dash="4,3")
    f.line(490, 110, 490, 188, dash="4,3")
    f.text(740, 215, "an error: bailout;", 9.5, fill=RED)
    f.text(740, 235, "check recovers with an error term,", 9.5, fill=RED)
    f.text(740, 255, "protect abandons the declaration", 9.5, fill=RED)
    f.write()


main()
