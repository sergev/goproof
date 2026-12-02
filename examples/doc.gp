// Package examples is a collection of small Goproof developments. They
// serve as acceptance tests for the checker.
//
// As in Go, all files in this directory form one package. Declarations may
// refer to each other across files, in any order. Each file covers one
// topic:
//
//	logic.gp    propositional and predicate logic, classical reasoning
//	eq.gp       equality, rewriting, universe polymorphism
//	bool.gp     Booleans, decidability, if and switch
//	nat.gp      Peano arithmetic by structural recursion, structures, axioms
//	list.gp     lists, methods, append and reverse
//	vec.gp      length-indexed vectors (an inductive family)
//	monoid.gp   interfaces, instances, embedding, a generic lemma
//	parity.gp   mutual recursion and mutual inductive predicates
//	gcd.gp      well-founded recursion, divisibility, and primes (std/nat)
//	datatypes.gp options, sums, subtypes, Fin, Booleans, pairs, and strings
//	order.gp    orders, generic lemmas, and calc on a user order (std/order)
//	tactics.gp  every tactic and combinator of the spec (doc/Language_Specification.md, §7)
package examples
