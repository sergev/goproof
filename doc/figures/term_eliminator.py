# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The parts of an eliminator, Nat.Rec, and its ι-reduction."""

from svg import Figure, LARGE, BLUE, GREEN, PURPLE, GRAY, YELLOW, GREY


def main():
    f = Figure(940, 410, LARGE)
    parts = [
        (PURPLE, ["Nat.Rec[u Level,", "motive Nat -> Sort(u)]"],
         ["motive: what is computed", "or proved for each n"]),
        (GREEN, ["(Zero motive(0),"],
         ["minor premise for Zero"]),
        (GREEN, ["Succ func(k Nat) motive(k) -> motive(k + 1),"],
         ["minor premise for Succ: gets k", "and the result for k (the IH)"]),
        (BLUE, ["t Nat)"],
         ["major premise: the value taken apart"]),
        (GRAY, ["motive(t)"],
         ["the result, for this t"]),
    ]
    y = 14
    for colour, code, note in parts:
        h = 26 * max(len(code), len(note)) + 8
        f.rect(10, y, 560, h, fill=colour[0], stroke=colour[1], width=1.2, rx=3)
        f.lines(20, y + 24, code, 9.5, anchor="start", mono=True, spacing=1.6)
        f.lines(590, y + 24, note,
                9.5, anchor="start", fill=GREY, spacing=1.35)
        y += h + 6
    y += 14
    f.rect(10, y, 920, 104, fill=YELLOW[0], stroke=YELLOW[1], width=1.2, rx=3)
    f.text(20, y + 26, "ι-reduction: the eliminator applied to a constructor", 9.5, anchor="start", weight="bold")
    for dy, lhs, rhs in ((58, "Nat.Rec(z, s, 0)", "z"), (88, "Nat.Rec(z, s, Succ(k))", "s(k, Nat.Rec(z, s, k))")):
        f.text(20, y + dy, lhs, 9.5, anchor="start", mono=True)
        f.text(270, y + dy, "⟶", 9.5, anchor="start")
        f.text(300, y + dy, rhs, 9.5, anchor="start", mono=True)
    f.text(920, y + 88, "recursion on k", 9.5, anchor="end", fill=GREY)
    f.write()


main()
