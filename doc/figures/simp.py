# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""How simp rewrites a proposition."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, PURPLE, GRAY, GREY


def main():
    f = Figure(940, 360, LARGE)
    f.box(20, 40, 150, 60, GRAY, "target P", 11)
    f.box(220, 20, 220, 100, BLUE, None)
    f.text(330, 42, "prop(P)", 11, weight="bold", mono=True)
    f.lines(330, 64, ["inside: &&, ||, !, ->, <->", "and == sides as terms", "then <-> / == rules at the head"], 9.5)
    f.box(220, 170, 220, 110, YELLOW, None)
    f.text(330, 192, "term(t)", 11, weight="bold", mono=True)
    f.lines(330, 214, ["arguments, bottom-up", "closed Nat arithmetic", "== rules at the head,", "to a fixed point"], 9.5)
    f.arrow(170, 70, 218, 70)
    f.arrow(330, 120, 330, 168)
    f.text(345, 150, "== sides", 9, anchor="start", fill=GREY)
    f.box(490, 20, 200, 100, PURPLE, None)
    f.text(590, 42, "rewriteTop", 11, weight="bold", mono=True)
    f.lines(590, 64, ["match, head first", "discharge hypotheses", "permutations must shrink"], 9.5)
    f.arrow(440, 70, 488, 70, both=True)
    f.arrow(440, 225, 560, 122)
    f.box(740, 20, 180, 100, GREEN, "Q, with\nh : P <-> Q", 10.5)
    f.arrow(690, 70, 738, 70)
    f.box(740, 170, 180, 110, GREEN, None)
    f.lines(830, 195, ["Q = True: close", "by h.mpr(True.Intro)", "", "else: new goal Q,", "?g := h.mpr(?n)"], 9.5)
    f.arrow(830, 120, 830, 168)
    f.text(470, 320, "proofs: CongrArg for terms; AndCongr, OrCongr, … for propositions; no axioms", 9.5, fill=GREY)
    f.write()


main()
