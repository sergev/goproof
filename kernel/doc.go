// Package kernel is the trusted core of Goproof. It type-checks terms of
// the core language and adds declarations to the environment only after
// checking them (doc/Language_Specification.md, §8).
//
// The kernel is the whole trust base of a proof, together with the axioms
// a declaration depends on (§8.7) and the statements of the theorems being
// relied on, as read by a person (§8.8). Everything else in Goproof — the
// parser, the elaborator, instance resolution, termination checking, and
// tactics — produces core terms that this package checks again. A bug
// outside the kernel can make a correct proof fail, but cannot make a false
// statement provable.
//
// Two rules keep this guarantee:
//
//   - There is no way to add a declaration to the environment without
//     checking it.
//   - The kernel stays small. It has no termination checker, unifier, or
//     instance resolution: recursion reaches it already compiled to
//     eliminators (§8.6), and terms reach it fully explicit (§8.5).
//
// The entry points are the Add methods of Env, and InitNat, InitString,
// and AddQuot, which declare the built-in types. The elaborator reads terms
// and declarations, and asks a TypeChecker about open terms (api.go); none
// of that changes the environment. An Env is not safe for concurrent use.
// Terms must not contain nil.
//
// The package uses only the Go standard library.
package kernel
