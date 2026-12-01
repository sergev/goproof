# M6b: Equation theorems and nested inductive types — tasks

M6b completes M6 in two ways. First, it states the defining equations of each recursive function as theorems (§8.6), which `unfold` (M7) and `simp` (M11) will use. Second, it accepts nested inductive types, such as a tree whose children are a `List` of trees. These are translated into mutual ones in the elaborator (§6.7.2), and the kernel does not change.

Design decisions:
- **One equation per case.** The equations come from the case tree of the body, as compiled from its `switch`. There is one equation per leaf of the tree. Its left side is the function applied to the constructor patterns that the leaf matches, and its right side is the leaf's value, with the recursive calls as calls of the function. The leaves do not overlap, so no equation needs hypotheses. A `default` that the tree splits into many leaves gives many equations. Beyond a limit (64), only the unfolding equation below is generated.
- **Names.** The equations of `f` are `f.Eq1`, `f.Eq2`, … in the order of the leaves. `f.Unfold` states `f(xs) == body`, with the recursive calls as calls of `f`. These names live in a namespace of the function, which this milestone adds. `#check` and `#print` show them, and a proof term can use them.
- **Proofs.**
  - **Structural recursion.** The equations hold by computation, so their proofs are `Eq.Refl`, which the kernel checks.
  - **Well-founded recursion.** The equations follow from the prelude's `WellFounded.FixEq`, which is proved without axioms.
  - **`f.Unfold`.** It is proved by the case split of the body, from the leaf equations.
- **Nested types become mutual ones.** In `type Tree[A Type] inductive { Node(label A, children List[Tree[A]]) }`, each nested occurrence `List[Tree[A]]` is replaced by an auxiliary type of the group. The auxiliary type `Tree.List[A]` is a copy of `List` specialized to `Tree[A]`, with the same constructor names. It is printed as the occurrence it stands for.
  - **Use as data.** Since its constructors have `List`'s names, `Node(1, Cons(t, Nil))` and `case Node(_, Cons(t, r)):` work unchanged. Recursion over a tree and its children is mutual structural recursion, as in M6.
  - **Conversions.** Generated conversions to and from `List[Tree[A]]`, with theorems that they are inverse, give access to `List`'s functions.
  - **What changes.** The kernel sees an ordinary mutual group. The children's type is not `List[Tree[A]]` itself, as it would be in Lean, whose kernel has nested types. This is a change to §6.7.2, to be recorded in T11.
- **Not in M6b.** `unfold` and `simp` themselves are tactics (M7, M11). Equations for non-recursive functions are not generated: `unfold` will unfold them by δ.

Do the tasks in order. Each one ends with something tested.

## T1. Equality lemmas
- [x] Add to the prelude what the equation proofs need:
  - `Eq.Symm`, `Eq.Trans`, and `CongrArg`;
  - `WellFounded.FixEq`: `hwf.Fix(F, x) == F(x, func(y, h) { hwf.Fix(F, y) })`.
- [x] Prove `FixEq` by `Acc.Rec` on the accessibility proof, with proof irrelevance, and no axioms.
- Done when:
  - `#axioms` reports none for these lemmas;
  - a test proves the unfolding of `count` (elab/testdata/wf.gp) from `FixEq` by `exact`.

## T2. Function namespaces
- [x] Give functions and theorems a namespace for their equations: `f.Eq1` resolves through `f`, and `T.f.Eq1` through a method `T.f`.
- [x] Reserve the names `Unfold` and `Eq1`, `Eq2`, … in it.
- [x] Add the namespace to the dependency order (§6.2): a use of `f.Eq1` depends on `f`.
- [x] Record the kernel names in §8.9.
- Done when: test files resolve and `#check` equations declared by hand under these names, and the clashes are reported.

## T3. Equations of structural recursion
- [x] After a function compiled by structural recursion is added, walk the case tree of its elaborated body: the `CasesOn` applications on its parameters and on their fields, through the `let`s and the generalized locals of `switch`.
- [x] State one equation per leaf, `f(patterns) == value`, where the value's recursive calls are calls of the constant `f`.
- [x] Prove each equation by `Eq.Refl`. If the kernel rejects one, report an internal error.
- [x] Apply the limit (64 equations) from the design decisions.
- Done when:
  - `add`, `fib` (with `k + 2`), `beqNat` (with `default`), `even2` (literals), and Vec's `append` have their equations;
  - `#check` shows them in Goproof syntax, such as `add.Eq2[m, k Nat]() add(m, k + 1) == Nat.Succ(add(m, k))`;
  - theorems use them with `exact`.

## T4. Equations of well-founded recursion
- [x] State the leaf equations of a function with a `decreasing` clause in the same way as in T3.
- [x] Prove each one: `f(patterns)` unfolds to `Fix`, `FixEq` gives `F(patterns, …)`, and the rest computes. Combine them with `Eq.Trans`.
- [x] Handle mutual groups: `FixEq` on the group's `PSum`, then the case of the member.
- Done when: `half`, `ack`, and the mutual `isEven`/`isOdd` of elab/testdata/decreasing.gp have their equations, and the kernel accepts the proofs.

## T5. Unfolding equations
- [x] State `f.Unfold : forall(xs) f(xs) == body`, with the recursive calls in `body` as calls of `f`.
- [x] Prove it by the case split of the body. Its motives are equations, and each leaf is proved by its leaf equation.
- [x] Generate it for every recursive function, also when the leaves exceed the limit.
- Done when: `f.Unfold` exists for every recursive function of elab/testdata/recursion.gp and decreasing.gp, and the kernel accepts it.

## T6. Nested occurrences
- [x] Find the nested occurrences in an inductive group: arguments of another inductive type that mention the group's types, as in `List[Tree[A]]` or `Prod[Nat, Tree[A]]`. Occurrences may nest, as in `List[List[Tree[A]]]`.
- [x] Each occurrence may mention only the group's parameters. Report an occurrence in an index, under a binder, or of a type that eliminates only into `Prop`, as an error that names it.
- [x] Remove the M4 error "nested", except for the occurrences that stay unsupported.
- Done when:
  - unit tests list the occurrences of several groups;
  - the rejected forms are reported.

## T7. Translation to a mutual group
- [x] For each distinct nested occurrence, add an auxiliary type to the group.
  - It is the occurrence's type specialized to its arguments, with the group's parameters. Its constructors are the original ones, with the same names, and with nested occurrences replaced in their fields.
  - It is named after its type in the namespace of the group's first type, as in `Tree.List`.
- [x] Replace the occurrences in all constructors by the auxiliary types, and check the group in the kernel as a mutual one. Derive its constants (M6 T1).
- [x] Print an auxiliary type as the occurrence it stands for, as in `List[Tree[A]]`, so that messages show what the user wrote.
- Done when: rose trees, trees with `Prod` children, and `List[List[Tree[A]]]` are accepted, with `#check` and `#print` of their types and constructors.

## T8. Conversions
- [x] Generate, for each auxiliary type, conversions to and from the original occurrence, by structural recursion, as in `Tree.List.ToList` and `Tree.List.OfList`.
- [x] Generate the theorems that the two conversions are inverse to each other, proved by structural recursion.
- [x] Name all of them in the auxiliary type's namespace, and record the names in §6.7.2.
- Done when:
  - `#eval` of a round trip computes;
  - the theorems are accepted, and `#axioms` reports no axioms.

## T9. Using nested types
- [x] Unqualified constructors and patterns resolve through the auxiliary type, as for any type, so `Node(1, Cons(t, Nil))` and `case Node(_, Cons(t, r)):` work.
- [x] Recursion over a tree and its children is mutual structural recursion, with no change to M6.
- [x] A `List` function applies to the children through `ToList`.
- Done when: test files define `size`, `flatten`, and `mirror` on rose trees, evaluate them, and get their equations (T3).

## T10. Tests
- [ ] Update examples/errors/inductive.gp: replace the nested case by one that stays unsupported (T6), and update its README entry.
- [ ] Add the new test files to the seeds of `FuzzCheck`, and add a fuzz check that every recursive function the elaborator accepts has its equations.
- Done when:
  - `go test ./...` passes;
  - the examples are formatted;
  - a limited fuzz run (CLAUDE.md) finds nothing.

## T11. Review
- [ ] Review `elab/` against spec §6.5, §6.7.2, §8.4–§8.6, and §8.9.
- [ ] Record in `doc/spec.md`:
  - the names and forms of the equations;
  - the translation of nested types, and that their fields have auxiliary types;
  - the conversions.
- [ ] Update `Roadmap.md` if M6b moved anything, and `CLAUDE.md` for the new files of `elab/`.
- Done when:
  - `go vet ./...` and `go test ./...` pass;
  - the documents agree with the code.
