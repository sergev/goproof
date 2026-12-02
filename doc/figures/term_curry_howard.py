# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""Propositions as types: each logical form and the type that proves it."""

from svg import Figure, LARGE, BLUE, GREEN, GRAY, GREY, LIGHT


def main():
    rows = [
        ("A implies B", "A -> B", "a function from proofs of A to proofs of B"),
        ("A and B", "A && B", "a pair: a proof of A and a proof of B"),
        ("A or B", "A || B", "a tagged union: Inl(a) or Inr(b)"),
        ("not A", "!A", "a function A -> False"),
        ("false", "False", "a type with no constructors: no proof"),
        ("true", "True", "a type with one constructor, True.Intro"),
        ("for every x, P(x)", "forall(x T) P(x)", "a dependent function: x to a proof of P(x)"),
        ("some x has P(x)", "exists(x T) P(x)", "a dependent pair: a witness and a proof"),
        ("A if and only if B", "A <-> B", "a pair of functions, mp and mpr"),
        ("a equals b", "a == b", "Eq.Refl(a), so a and b must be the same"),
    ]
    top, step = 60, 34
    f = Figure(940, top + step * len(rows) + 10, LARGE)
    f.box(10, 10, 190, 36, GRAY, "logic", 10, weight="bold")
    f.box(210, 10, 210, 36, BLUE, "proposition", 10, weight="bold")
    f.box(430, 10, 500, 36, GREEN, "a proof of it is", 10, weight="bold")
    for i, (logic, prop, proof) in enumerate(rows):
        y = top + i * step
        if i % 2 == 0:
            f.rect(10, y, 920, step, fill=LIGHT, stroke="none")
        f.text(20, y + 23, logic, 9.5, anchor="start", fill=GREY)
        f.text(220, y + 23, prop, 9.5, anchor="start", mono=True)
        f.text(440, y + 23, proof, 9.5, anchor="start")
    f.write()


main()
