# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""A cache entry, and what its key hashes."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, PURPLE, GRAY, GREY


def main():
    f = Figure(940, 330, LARGE)
    f.text(130, 30, "key = SHA-256 of", 10.5, weight="bold")
    for i, s in enumerate(["cache Version", "import path", "file names and contents",
                           "imports' paths and keys"]):
        f.box(30, 45 + i * 50, 200, 40, GRAY, s, 10)
    f.curve(232, 150, 265, 150, 265, 65, 298, 65)
    f.text(600, 30, "<hash of path>.gpo   (encoding/gob)", 10.5, weight="bold")
    rows = [
        (GRAY, "Version, Key", "rejected unless both match"),
        (GREEN, "Records", "replayed through the kernel"),
        (BLUE, "View", "names, methods, instances, @simp: elab.Restore"),
        (YELLOW, "Output", "directive output, printed again"),
    ]
    for i, (c, name, what) in enumerate(rows):
        y = 45 + i * 50
        f.box(300, y, 150, 40, c, name, 10.5)
        f.text(465, y + 25, what, 9.5, anchor="start", fill=GREY)
    f.box(300, 255, 620, 55, GREEN, None)
    f.text(610, 278, "Records are encoded as tables of names, levels, and terms:", 9.5)
    f.text(610, 298, "each stored once, referring to its parts by smaller indices", 9.5)
    f.write()


main()
