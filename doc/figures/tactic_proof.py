# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""A small proof: the goals after each tactic, and the term they build."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GRAY, GREY


def main():
    f = Figure(940, 430, LARGE)
    f.text(20, 26, "theorem Swap(a, b Prop) a && b -> b && a { … }", 10.5, anchor="start", mono=True)
    rows = [
        ("start", "?g : a && b -> b && a", "", BLUE),
        ("intro h", "?g1 : b && a   (h in context)", "?g := λ(h). ?g1", BLUE),
        ("constructor", "?p : b    ?q : a", "?g1 := And.Mk(?p, ?q)", BLUE),
        ("exact h.right", "?q : a", "?p := h.right", BLUE),
        ("exact h.left", "no goals", "?q := h.left", GREEN),
    ]
    y = 50
    for tac, goals, assign, c in rows:
        f.text(20, y + 26, tac, 10, anchor="start", mono=True)
        f.box(170, y, 330, 40, c, goals, 10, mono=True)
        if assign:
            f.box(560, y, 360, 40, YELLOW, assign, 10, mono=True)
            f.arrow(502, y + 20, 558, y + 20)
        y += 60
    f.box(170, 360, 750, 50, GREEN, "proof: λ(h). And.Mk(h.right, h.left)   — then checked by the kernel", 10.5, mono=True)
    f.text(530, 40, "assignments", 9.5, fill=GREY)
    f.write()


main()
