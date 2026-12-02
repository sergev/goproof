# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""An expression tree before and after constant folding."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GREY, INK


def node(f, x, y, label, colour):
    f.rect(x - 26, y - 18, 52, 36, fill=colour[0], stroke=colour[1], width=1.2, rx=10)
    f.text(x, y + 7, label, 12, mono=True)


def edge(f, x1, y1, x2, y2):
    f.line(x1, y1 + 18, x2, y2 - 18, stroke=INK, width=1.2)


def main():
    f = Figure(940, 340, LARGE)
    # Before: Plus(Times(Num(2), Num(3)), Plus(Var(0), Num(0))).
    f.text(210, 24, "e", 11, weight="bold", mono=True)
    node(f, 210, 60, "+", BLUE)
    node(f, 110, 150, "*", BLUE)
    node(f, 310, 150, "+", BLUE)
    for x, y, s, c in [(55, 240, "2", GREEN), (165, 240, "3", GREEN), (255, 240, "x0", YELLOW), (365, 240, "0", GREEN)]:
        node(f, x, y, s, c)
    edge(f, 210, 60, 110, 150)
    edge(f, 210, 60, 310, 150)
    edge(f, 110, 150, 55, 240)
    edge(f, 110, 150, 165, 240)
    edge(f, 310, 150, 255, 240)
    edge(f, 310, 150, 365, 240)
    f.text(110, 290, "2 * 3 folds to 6", 9.5, fill=GREY)
    f.text(310, 290, "x0 + 0 folds to x0", 9.5, fill=GREY)
    # Arrow.
    f.arrow(430, 150, 560, 150, width=1.5)
    f.text(495, 140, "fold", 11, weight="bold", mono=True)
    # After: Plus(Num(6), Var(0)).
    f.text(730, 24, "e.fold()", 11, weight="bold", mono=True)
    node(f, 730, 60, "+", BLUE)
    node(f, 660, 150, "6", GREEN)
    node(f, 800, 150, "x0", YELLOW)
    edge(f, 730, 60, 660, 150)
    edge(f, 730, 60, 800, 150)
    f.text(470, 325, "with x0 = 10, both evaluate to 16", 10, fill=GREY)
    f.write()


main()
