# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""A sequence diagram: checking double and DoubleTwo, then a cache hit."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GRAY, GREY, RED

COLS = [("goproof check", 80, GRAY), ("cache", 250, YELLOW), ("elab", 430, BLUE),
        ("TypeChecker", 640, GREEN), ("Env", 840, GREEN)]


def main():
    f = Figure(940, 900, 1.5)
    x = {name: cx for name, cx, _ in COLS}
    for name, cx, c in COLS:
        f.box(cx - 75, 10, 150, 36, c, name, 11, weight="bold")
        f.line(cx, 46, cx, 885, stroke=GREY, dash="3,4")
    y = [70]

    def msg(a, b, label, ret=False, note=None):
        f.arrow(x[a], y[0], x[b], y[0], dash="5,3" if ret else None)
        mid = (x[a] + x[b]) / 2
        f.text(mid, y[0] - 6, label, 10, fill=GREY if ret else "#333333")
        if note:
            f.text(x[b] + (8 if x[b] > x[a] else -8), y[0] + 4, note, 8, anchor="start" if x[b] > x[a] else "end", fill=GREY)
        y[0] += 39

    def section(label):
        f.text(14, y[0] - 5, label, 10, anchor="start", weight="bold", fill=RED)
        f.line(14, y[0], 926, y[0], stroke=RED, dash="2,4")
        y[0] += 26

    section("first run: cache miss")
    msg("goproof check", "cache", "Load(path, key)")
    msg("cache", "goproof check", "nil: no entry", ret=True)
    msg("goproof check", "elab", "Check(files)")
    msg("elab", "Env", "AddDefinition(double, λn. Nat.Add n n)")
    msg("Env", "elab", "nil; recorded", ret=True)
    msg("elab", "TypeChecker", "rfl: IsDefEq(double 2, 4)")
    msg("TypeChecker", "elab", "true: δ unfolds double, 2 + 2 computed", ret=True)
    msg("elab", "Env", "AddTheorem(DoubleTwo, Eq.Refl …)")
    msg("Env", "elab", "nil: checked again, recorded", ret=True)
    msg("elab", "goproof check", "Package, no diagnostics", ret=True)
    msg("goproof check", "Env", "Records()[start:]")
    msg("Env", "goproof check", "2 records", ret=True)
    msg("goproof check", "cache", "Store(entry)")
    section("second run: cache hit")
    msg("goproof check", "cache", "Load(path, key)")
    msg("cache", "goproof check", "entry: records, view", ret=True)
    msg("goproof check", "Env", "Replay(double)")
    msg("Env", "goproof check", "nil: checked again", ret=True)
    msg("goproof check", "Env", "Replay(DoubleTwo)")
    msg("Env", "goproof check", "nil: checked again", ret=True)
    msg("goproof check", "elab", "Restore(view)")
    f.write()


main()
