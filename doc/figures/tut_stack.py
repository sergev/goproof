# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""Running the compiled code of 2 + x1 * 3 with x1 = 11."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GREY


def main():
    f = Figure(940, 260, LARGE)
    steps = [("Push(2)", [2]), ("Load(1)", [11, 2]), ("Push(3)", [3, 11, 2]),
             ("IMul", [33, 2]), ("IAdd", [35])]
    x0, dx, w = 20, 185, 150
    bottom = 235
    for i, (instr, stack) in enumerate(steps):
        x = x0 + i * dx
        f.box(x, 10, w, 40, BLUE, instr, 11, mono=True)
        if i:
            f.arrow(x - dx + w, 30, x - 2, 30)
        # The stack after the instruction; its top, the head of the list, is up.
        for j, v in enumerate(reversed(stack)):
            top = j == len(stack) - 1
            colour = GREEN if i == len(steps) - 1 else (YELLOW if top else ("#f5f5f5", "#999999"))
            f.box(x + 30, bottom - 40 * (j + 1), w - 60, 36, colour, str(v), 11, mono=True)
        f.line(x + 20, bottom + 2, x + w - 20, bottom + 2, width=1.5)
    f.text(20, 85, "stack after each instruction, top up", 9.5, anchor="start", fill=GREY)
    f.write()


main()
