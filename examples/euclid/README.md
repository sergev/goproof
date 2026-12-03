# Euclid's Elements in System E

These packages port propositions of Euclid's *Elements* from the Lean proofs of Elements-of-Euclid, which state them in System E (Avigad, Dean, and Mumma, "A formal system for Euclid's Elements", *Review of Symbolic Logic*, 2009), through its library `SystemE`, ported from [LeanEuclid](https://github.com/loganrjmurphy/LeanEuclid) (MIT).

The directory is a module (`goproof.mod`, `module euclid`):

| Package | Contents |
|:---|:---|
| [systeme](systeme) | the sorts, relations, and inference rules of System E that the propositions use, as axioms |
| [book1](book1) | Book I: Proposition 1 and 1′ |

```
goproof check examples/euclid/...
```

`TestEuclid` in `cmd/goproof` checks both packages, with no errors and no `sorry`. `#axioms` lists the rules of System E each proposition uses.

## From Lean

| Lean | Goproof |
|:---|:---|
| `axiom Point : Type` | `axiom Point() Type` |
| `opaque Point.onLine : Point → Line → Prop` | `axiom OnLine(p Point, L Line) Prop` |
| `abbrev distinctPointsOnLine …` | `func DistinctPointsOnLine(…) Prop { … }` |
| `ℝ`, the lengths | `Real`, an axiomatized `LinearOrderedField`, so that `linarith` works |
| `\|(a─b)\|` | `Len(a, b)` |
| `c.onLine AB` | `OnLine(c, AB)` |
| `∀ (a b : Point) (AB : Line), h → …` | parameters `(a, b Point, AB Line, h …)` |
| `∃ c : Point, p ∧ q ∧ ¬r` | `∃(c Point) p ∧ q ∧ ¬r`, which `goproof fmt` writes `exists(c Point) p && q && !r` |
| an axiom's hypotheses joined by `∧` | separate parameters |
| `euclid_apply circle_from_points a b as BCD` | `BCD, ha1, hb1 := CircleFromPoints(a, b, hab)` |
| `euclid_finish` | explicit steps, with `linarith` for the metric ones |

## Gaps

| Lean | Rule | Written as |
|:---|:---|:---|
| `c.onLine AB`, a method on an axiomatized sort | a receiver must be a type declared by `type` (spec §6.5) | `OnLine(c, AB)` |
| `\|(a─b)\|` | `\|` is bitwise or, and `─` is not a token (spec §4.6) | `Len(a, b)` |
| `α`, `β` for circles | `α` looks like `a`, a warning (spec §4.4.1) | `C1`, `C2`, or Euclid's `BCD`, `ACE` |
| `euclid_finish`, which saturates the diagram | no such tactic | the diagrammatic facts are derived step by step: that the circles meet, and that `c` is off `AB` |
| an instance given as an axiom | an instance is a literal (spec §6.8) | `RealField` lists the members of the axiom `realField` |
