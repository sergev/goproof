# Goproof Tutorial

This tutorial is a first introduction to Goproof for Go programmers. Step by step, it writes functions, states facts about them, and proves those facts. The first example is small: doubling a number. The second is bigger: a tiny compiler for arithmetic expressions, proved correct. No knowledge of logic or proof assistants is assumed. Unfamiliar words are explained in [Terminology.md](Terminology.md), and every detail of the language is in [Language_Specification.md](Language_Specification.md) ("the spec").

Every example in this tutorial is checked by Goproof's tests, so you can copy it and it will work.

## 1. What Goproof is

In Go, you write a function and test it on a few inputs. A test can show a bug, but never its absence. In Goproof, you write a function and *prove* a property for *all* inputs. The checker verifies the proof, and if it accepts it, the property holds.

Three ideas make this work:

- **Functions are mathematical.** A Goproof function has no side effects, no loops, and always terminates. It computes by recursion and `switch`.
- **Statements are types.** `double(n) == n + n` is a type, called a *proposition*. A *proof* of it is a value of that type.
- **Proofs are built by tactics.** You rarely write proof values by hand. Instead, a `theorem` contains *tactics*, commands like `induction` or `rewrite`, that build the proof step by step, while Goproof shows you what remains to prove.

A small trusted *kernel* checks every definition and proof. The rest of Goproof only helps you write them:

![From source file to checked proof. Only the kernel is trusted.](figures/tut_workflow.svg)

## 2. Getting started

Goproof needs Go 1.24 or later. In the Goproof source tree, install the command:

```sh
go install ./cmd/goproof
```

Like a Go program, a Goproof project is a *module*: a directory with a file `goproof.mod`. Each subdirectory is a *package*, and source files end in `.gp`.

```sh
mkdir hello && cd hello
echo "module example.com/hello" > goproof.mod
```

Two commands do the work:

```sh
goproof check .       # check the package in this directory
goproof fmt -w .      # format the files, like gofmt
```

`goproof check` prints nothing but the output of directives such as `#eval` when everything is correct. Otherwise it prints errors, like the Go compiler: file, line, column, and message. For an unfinished proof, it also shows what is left to prove (§4.4). A package that checks is cached, so the next check is fast.

An editor makes proofs much easier to write, because it shows the goals at the cursor as you type. For VS Code, build the extension with `make vscode` in the source tree, which needs npm, and install it with `code --install-extension vscode/goproof-*.vsix`. A panel beside the editor then shows the goals before and after the tactic at the cursor, errors appear as you type, and hovering over a name shows its type. Other editors can use the language server, `goproof lsp`, directly ([Editor.md](Editor.md)).

## 3. First steps

Put this in `hello/first.gp`:

```go
package hello

func square(n Nat) Nat { n * n }

func max(a, b Nat) Nat { if a < b { b } else { a } }

#eval square(12)   // 144
#eval max(3, 7)    // 7
#check square      // square(n Nat) Nat
#reduce square(3)  // 9
```

Things to notice:

- **`Nat`** is the type of natural numbers: 0, 1, 2, and so on, without limit. There are no negative numbers in `Nat`, and `3 - 5` is `0`. For negative numbers there is `Int`.
- **A function body is an expression.** There is no `return`: the body `{ n * n }` is the result. `if` is an expression too, and needs an `else`.
- **Directives** start with `#`. `#eval` computes a value, `#check` prints a type, and `#reduce` simplifies a term as far as possible. They print when the package is checked. A computation can be too large for the machine: when the checker's memory nears its limit, 4GiB unless `goproof check -maxmem=size` says otherwise, the check stops with an error, `memory limit exceeded`. A computation that only runs long is stopped by `goproof check -timeout=10s`, with an error `time limit exceeded`.

## 4. Example 1: doubling

### 4.1 A recursive function

Natural numbers are built from two *constructors*: `Zero`, and `Succ(k)`, the successor `k + 1`. So `3` is `Succ(Succ(Succ(Zero)))`. A function on `Nat` can `switch` on these two cases, as a Go type switch does:

```go
func double(n Nat) Nat {
	switch n {
	case Zero:    Zero
	case Succ(k): Succ(Succ(double(k)))
	}
}
```

`double(3)` is `Succ(Succ(double(2)))`, and so on down to `double(0)`. The recursive call is on `k`, a part of `n`, so the recursion always ends. Goproof checks this: a function that might loop forever is rejected. Every case must be covered too, or the `switch` is an error.

### 4.2 A first theorem

A `theorem` looks like a function. After its parameters comes the statement, and the body is a block of tactics:

<!-- continue -->
```go
#eval double(3) // 6

theorem DoubleTwo() double(2) == 4 {
	rfl
}
```

`DoubleTwo` has no parameters, so it is a fact about two numbers. The tactic `rfl` (reflexivity) proves an equation whose two sides compute to the same value. This is a test, written as a theorem.

The real goal is a statement for every `n`:

<!-- continue -->
```go
theorem DoubleAdd(n Nat) double(n) == n + n {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): show Nat.Succ(Nat.Succ(double(k))) == Nat.Succ(k) + Nat.Succ(k)
		rewrite ih
		omega
	}
}
```

The parameter `n Nat` means "for every natural number `n`". `rfl` alone fails here: `double(n)` cannot compute while `n` is unknown.

### 4.3 Induction, step by step

A proof by *induction* on `n` proves two things:

- **The base case:** the statement for `Zero`.
- **The step:** the statement for `Succ(k)`, *assuming* it holds for `k`. The assumption is the *induction hypothesis*, named `ih` here.

Together they cover every number: 0 by the base case, then 1 from 0, 2 from 1, and so on. It is the proof-world twin of the recursive function.

At each point of a proof, Goproof keeps a list of *goals*. A goal is what is left to prove, together with the *hypotheses* that may be used. Here is how the tactics transform the goals:

![The goals of DoubleAdd. Each tactic transforms the first goal, until none is left.](figures/tut_goals.svg)

- **`induction n`** replaces the goal by two goals, one per case.
- **`rfl`** closes the base case: `double(Zero)` computes to `Zero`, and so does `Zero + Zero`.
- **`show`** restates the goal in a form that is equal by computation. Here, it unfolds `double(Succ(k))` one step. It is optional, but it makes the proof easier to read.
- **`rewrite ih`** replaces `double(k)` by `k + k` in the goal, using the equation `ih`.
- **`omega`** proves the remaining arithmetic fact, `(k + k) + 2 == (k + 1) + (k + 1)`, automatically.

### 4.4 When a proof fails

Mistakes are normal, and the messages help. Suppose the step is attempted with `rfl` only:

<!-- errors -->
```go
func double(n Nat) Nat {
	switch n {
	case Zero:    Zero
	case Succ(k): Succ(Succ(double(k)))
	}
}

theorem DoubleAdd(n Nat) double(n) == n + n {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): rfl // ERROR "not definitionally equal"
	}
}
```

Goproof reports the error, followed by the goal at that point, with its hypotheses and its target after `|-`:

```text
first.gp:13:20: error: rfl: double(Nat.Succ(k)) and Nat.Succ(k) + Nat.Succ(k) are not definitionally equal
first.gp:13:20: note: k Nat
first.gp:13:20: note: ih double(k) == k + k
first.gp:13:20: note: |- double(Nat.Succ(k)) == Nat.Succ(k) + Nat.Succ(k)
```

In an editor with the extension, the goal panel shows the same goals as you move the cursor through the proof. Without one, to see the goals at any point of a proof that works, write `trace` there: it prints them in the same form, as a note, and changes nothing. A forgotten case is reported too ("missing case Succ"). And when you do not know a proof yet, write `sorry`: it closes any goal, and Goproof warns "declaration uses sorry", so the hole is not forgotten.

### 4.5 Letting the machine work

Arithmetic proofs are tedious, so Goproof has automation. `omega` proves linear facts about `Nat` and `Int` from the hypotheses: `+`, `-`, comparisons, and multiplication by constants. With `unfold`, which replaces a function by its definition, the step becomes:

<!-- continue -->
```go
theorem DoubleAdd2(n Nat) double(n) == n + n {
	induction n {
	case Zero:        rfl
	case Succ(k, ih): unfold double; omega
	}
}
```

Tactics on one line are separated by `;`, as Go statements are.

## 5. Propositions and logic

Equations are only one kind of proposition. Others are built with operators that Go programmers know from `bool`, though here they combine propositions, of type `Prop`:

| Proposition | Meaning | To prove it | To use a proof `h` |
|:---|:---|:---|:---|
| `P && Q` | both | `constructor`, then two goals | `h1, h2 := h` |
| `P \|\| Q` | at least one | `left` or `right` | `cases h` |
| `P -> Q` | if `P` then `Q` | `intro hp`, then prove `Q` | `h(hp)`, or `apply h` |
| `!P` | not `P` | `intro hp`, then prove `False` | `h(hp)` is `False` |
| `forall(x T) P` | for every `x` | `intro x` | `h(a)`, or `specialize h(a)` |
| `exists(x T) P` | for some `x` | `exists a` | `cases h` |
| `a == b` | equal | `rfl`, `rewrite`, `omega`, … | `rewrite h`, or `subst h` if a side is a variable |

A proof of `P -> Q` is a function from proofs of `P` to proofs of `Q`, so using it is a function call. Parameters of a theorem are hypotheses: `(h P && Q)` reads "given a proof `h` of `P && Q`".

```go
package hello

theorem AndSwap[P, Q Prop](h P && Q) Q && P {
	h1, h2 := h
	constructor
	exact h2
	exact h1
}

theorem OrSwap[P, Q Prop](h P || Q) Q || P {
	cases h {
	case Inl(hp): right; exact hp
	case Inr(hq): left; exact hq
	}
}

theorem Contra[P, Q Prop](hpq P -> Q, hnq !Q) !P {
	intro hp
	exact hnq(hpq(hp))
}

theorem AllBelow() forall(n Nat) n < n + 1 {
	intro n
	omega
}

theorem Square49() exists(n Nat) n * n == 49 {
	exists 7
}
```

New things here:

- **Implicit parameters.** `[P, Q Prop]` are *implicit*: they are not passed by the caller, but found from the other arguments, as Go infers type arguments of generics. `AndSwap` works for any two propositions.
- **`exact e`** closes the goal with the proof `e`.
- **`h1, h2 := h`** takes a proof of `P && Q` apart, as Go takes apart multiple values.
- **`cases h`** splits on how `h` was built. A proof of `P || Q` is either `Inl(hp)` with `hp` a proof of `P`, or `Inr(hq)`.
- **`exists 7`** gives the witness; the remaining goal `7 * 7 == 49` is closed by computation.

## 6. Example 2: a verified compiler

The bigger example builds, in a few steps, the core of a compiler for arithmetic expressions: an interpreter, an optimizer, and a translation to a stack machine. Each step comes with a proof that it is correct.

### 6.1 Expressions as a type

An expression is a number, a variable, a sum, or a product. In Go this would be an interface with four struct types. In Goproof it is one *inductive type*, with four constructors:

```go
package calc

type Expr inductive {
	Num(n Nat)
	Var(i Nat)
	Plus(a, b Expr)
	Times(a, b Expr)
}
```

`Plus` and `Times` contain expressions themselves, so expressions are trees. Variables are numbered: `Var(0)`, `Var(1)`, and so on. Constructors are called like functions, `Expr.Plus(Num(2), Var(0))`; the prefix `Expr.` may be left out where the expected type is known to be `Expr`.

### 6.2 An interpreter

The value of an expression depends on the values of its variables, given by an *environment*: a function from variable numbers to values.

<!-- continue -->
```go
type Env = func(i Nat) Nat

func (e Expr) eval(env Env) Nat {
	switch e {
	case Num(n):      n
	case Var(i):      env(i)
	case Plus(a, b):  a.eval(env) + b.eval(env)
	case Times(a, b): a.eval(env) * b.eval(env)
	}
}

func env0(i Nat) Nat { i + 10 }

#eval Expr.Plus(Num(2), Times(Var(1), Num(3))).eval(env0) // 35
```

`eval` is a *method*, declared with a receiver as in Go. `type Env = …` is an alias, and functions are values, as in Go. With `env0`, the variable `Var(1)` is 11, so the expression `2 + x₁ * 3` is 35.

### 6.3 An optimizer

The optimizer does *constant folding*: it computes the parts of an expression that have no variables, and drops additions of zero. It builds sums and products through two helpers, which simplify as they build:

<!-- continue -->
```go
func mkPlus(a, b Expr) Expr {
	switch a, b {
	case Num(x), Num(y): Num(x + y)
	case Num(0), _:      b
	case _, Num(0):      a
	default:             Plus(a, b)
	}
}

func mkTimes(a, b Expr) Expr {
	switch a, b {
	case Num(x), Num(y): Num(x * y)
	default:             Times(a, b)
	}
}

func (e Expr) fold() Expr {
	switch e {
	case Plus(a, b):  mkPlus(a.fold(), b.fold())
	case Times(a, b): mkTimes(a.fold(), b.fold())
	default:          e
	}
}

#eval Expr.Plus(Num(0), Times(Num(2), Num(3))).fold() // Expr.Num(6)
```

A `switch` may look at several values at once, and patterns may be nested: `Num(0)` matches only the number zero, and `_` matches anything. Cases are tried in order, as in Go.

![Constant folding works bottom-up. Both trees have the same value in every environment.](figures/tut_expr.svg)

### 6.4 Proving a helper correct

The optimizer is correct if it never changes the value of an expression. That is proved in two steps, first for `mkPlus`:

<!-- continue -->
```go
theorem PlusEval(a, b Expr, env Env) mkPlus(a, b).eval(env) == a.eval(env) + b.eval(env) {
	cases a {
	case Num(x):
		cases b {
		case Num(y): rfl
		default:
			cases x {
			case Zero: simp
			default:   rfl
			}
		}
	default:
		cases b {
		case Num(y):
			cases y {
			case Zero: simp
			default:   rfl
			}
		default: rfl
		}
	}
}
```

The proof follows the `switch` of `mkPlus`. `cases a` splits on the constructor of `a`. A `default` case in a tactic block handles every remaining constructor, each as a goal of its own. Once the constructors are known, `mkPlus` computes, and most goals are closed by `rfl`. Where a zero was dropped, the goal is `b.eval(env) == 0 + b.eval(env)`, which `simp` proves: it rewrites with known equations, here `0 + x == x`.

`mkTimes` is simpler:

<!-- continue -->
```go
theorem TimesEval(a, b Expr, env Env) mkTimes(a, b).eval(env) == a.eval(env) * b.eval(env) {
	cases a {
	case Num(x):
		cases b {
		case Num(y): rfl
		default:     rfl
		}
	default:
		rfl
	}
}
```

### 6.5 Proving the optimizer correct

Now the main theorem, by induction on the expression:

<!-- continue -->
```go
theorem FoldCorrect(e Expr, env Env) e.fold().eval(env) == e.eval(env) {
	induction e {
	case Plus(a, b, iha, ihb):
		show mkPlus(a.fold(), b.fold()).eval(env) == a.eval(env) + b.eval(env)
		rewrite PlusEval, iha, ihb
	case Times(a, b, iha, ihb):
		show mkTimes(a.fold(), b.fold()).eval(env) == a.eval(env) * b.eval(env)
		rewrite TimesEval, iha, ihb
	default:
		rfl
	}
}
```

Induction works on any inductive type, not only on `Nat`. For a tree, there is one induction hypothesis per subtree: in the case `Plus(a, b)`, `iha` says that folding `a` keeps its value, and `ihb` the same for `b`.

![Induction on expressions: a property of the subtrees gives the property of the tree.](figures/tut_induction.svg)

In the `Plus` case, `show` unfolds `fold` and `eval` one step. Then `rewrite PlusEval` uses the lemma of §6.4, which turns `mkPlus(…).eval(env)` into a sum, and the induction hypotheses finish the job. `rewrite` tries `rfl` at the end, so nothing is left.

This is how bigger proofs are built: state small lemmas such as `PlusEval` first, then use them by name, as you would call helper functions.

### 6.6 A stack machine

A real compiler translates to machine code. Here the machine has a stack of numbers and four instructions:

<!-- continue -->
```go
type Instr inductive {
	Push(n Nat)
	Load(i Nat)
	IAdd
	IMul
}

type Code = List[Instr]
type Stack = List[Nat]
```

`List[A]` is the predeclared list type, with constructors `Nil` and `Cons(head, tail)`. Type parameters are written in brackets, as in Go generics. Like a Go slice, a list can be written as a literal: `Code{Push(2), IAdd}`, or just `{Push(2), IAdd}` where the type is expected. `{}` is the empty list.

The compiler emits code for the operands, then the operation. It takes the code to emit after the expression, `rest`, which avoids appending lists:

<!-- continue -->
```go
func (e Expr) compileTo(rest Code) Code {
	switch e {
	case Num(n):      Cons(Push(n), rest)
	case Var(i):      Cons(Load(i), rest)
	case Plus(a, b):  a.compileTo(b.compileTo(Cons(IAdd, rest)))
	case Times(a, b): a.compileTo(b.compileTo(Cons(IMul, rest)))
	}
}

func (e Expr) compile() Code { e.compileTo({}) }
```

The machine runs the code. `Push` and `Load` push a number. `IAdd` and `IMul` pop two numbers and push the result. When the code ends, or the stack is too short, the machine stops:

<!-- continue -->
```go
func run(c Code, env Env, s Stack) Stack {
	switch c, s {
	case Cons(Push(n), rest), _:                run(rest, env, Cons(n, s))
	case Cons(Load(i), rest), _:                run(rest, env, Cons(env(i), s))
	case Cons(IAdd, rest), Cons(y, Cons(x, t)): run(rest, env, Cons(x+y, t))
	case Cons(IMul, rest), Cons(y, Cons(x, t)): run(rest, env, Cons(x*y, t))
	default:                                    s
	}
}

#eval Expr.Plus(Num(2), Times(Var(1), Num(3))).compile()
// {Instr.Push(2), Instr.Load(1), Instr.Push(3), Instr.IMul, Instr.IAdd}
#eval run(Expr.Plus(Num(2), Times(Var(1), Num(3))).compile(), env0, {}) // {35}
#eval run({Push(2), Push(3), IAdd}, env0, {})                           // {5}
```

![Running the compiled code of 2 + x₁ * 3 with x₁ = 11. The result is the value of the expression.](figures/tut_stack.svg)

### 6.7 Proving the compiler correct

The compiled code must leave the value of the expression on the stack. Stated directly, for `compile`, the theorem cannot be proved by induction: inside `Plus(a, b)`, the code of `a` runs with more code after it, and the hypothesis would be about code with nothing after it. The solution is to prove a *more general* statement, for any code `c` after the expression, and any stack `s`:

<!-- continue -->
```go
theorem CompileCorrect(e Expr, env Env, c Code, s Stack) run(e.compileTo(c), env, s) == run(c, env, Cons(e.eval(env), s)) {
	induction e generalizing c, s {
	case Plus(a, b, iha, ihb):  rewrite iha, ihb
	case Times(a, b, iha, ihb): rewrite iha, ihb
	default:                    rfl
	}
}

theorem RunCompile(e Expr, env Env) run(e.compile(), env, {}) == Stack{e.eval(env)} {
	exact CompileCorrect(e, env, {}, {})
}
```

- **`generalizing c, s`** makes the induction hypotheses hold for *every* `c` and `s`, not only for the ones in the goal. That is needed, since `a`'s code runs before different code, on a different stack.
- **Rewriting with `iha`** runs the code of `a`. Then **`ihb`** runs the code of `b`, on a stack that now holds the value of `a`. What is left is one `IAdd` step, which `rfl` checks by computation.
- **`RunCompile`** is the special case. A theorem can be used like a function: `CompileCorrect(e, env, {}, {})` is the proof for those arguments.

Generalizing before induction is the most common trick in proofs about programs, much like adding an accumulator parameter to a recursive function.

## 7. Structures and interfaces

A `struct` is a type with one constructor and named fields. Values are written as composite literals, as in Go:

<!-- continue -->
```go
type Point struct {
	x, y Nat
}

func (p Point) swap() Point { Point{p.y, p.x} }

theorem SwapSwap(p Point) p.swap().swap() == p {
	rfl
}

#eval Point{1, 2}.swap() // Point.Mk(2, 1)
```

An `interface` is like a Go interface, with two differences. Its members may be *laws*, facts that every implementation must prove. And a type implements it only by an explicit `instance`, which gives the members and the proofs:

<!-- continue -->
```go
type Sized[A Type] interface {
	size(a A) Nat
	sizePos(a A) 0 < size(a)
}

func (e Expr) nodes() Nat {
	switch e {
	case Plus(a, b):  a.nodes() + b.nodes() + 1
	case Times(a, b): a.nodes() + b.nodes() + 1
	default:          1
	}
}

theorem NodesPos(e Expr) 0 < e.nodes() {
	cases e {
	case Plus(a, b):  show 0 < a.nodes() + b.nodes() + 1; omega
	case Times(a, b): show 0 < a.nodes() + b.nodes() + 1; omega
	default:          show 0 < 1; omega
	}
}

instance SizedExpr Sized[Expr] {
	size:    Expr.nodes,
	sizePos: NodesPos,
}
```

Generic code states what it needs with a constraint, `[A Sized]`, as Go generics do. It may use the members, and the laws too:

<!-- continue -->
```go
func sum2[A Sized](a, b A) Nat { size(a) + size(b) }

theorem Sum2Pos[A Sized](a, b A) 1 < sum2(a, b) {
	h1 := sizePos(a)
	h2 := sizePos(b)
	show 1 < size(a) + size(b)
	omega
}

#eval sum2(Expr.Num(1), Expr.Plus(Num(1), Num(2))) // 4
```

`h1 := sizePos(a)` adds a hypothesis, `0 < size(a)`, which `omega` then uses. The operators `+`, `*`, `<`, and `==` are themselves interfaces, which is why they work on `Nat`, `Int`, and your own types alike.

## 8. The standard library and automation

The standard library holds definitions and proved facts, ready to use. Packages are imported as in Go:

```go
package hello

import "std/list"

func evens(n Nat) List[Nat] {
	switch n {
	case Zero:    Nil
	case Succ(k): Cons(2 * k, evens(k))
	}
}

#eval evens(4).Reverse() // {0, 2, 4, 6}

theorem EvensRevRev(n Nat) evens(n).Reverse().Reverse() == evens(n) {
	exact evens(n).ReverseReverse()
}
```

`std/list` provides `Length`, `Append`, `Map`, `Reverse`, and many theorems about them, such as `ReverseReverse`. The packages are listed in spec §9, and their sources are in the directory `std/`, with a guide to them in [std/README.md](../std/README.md). Besides lists, there are:

- **Data types:** `std/option`, `std/sum`, `std/subtype`, `std/fin`, and the laws of the prelude's types in `std/bool`, `std/prod`, and `std/strings`.
- **Orders:** `std/order`, with `Preorder`, `PartialOrder`, `LinearOrder`, and `Min` and `Max` for any of them.
- **Arithmetic:** `std/nat`, with divisibility, `Gcd`, primes, and powers, and `std/rat`, the rational numbers, as reduced fractions: `#eval rat.Frac(1, 2) + rat.Frac(1, 3)` prints `5/6`.
- **Sets:** `std/set`, sets as predicates.

`@derive` writes the instances that make `decide` and defaults work on your own types:

```go
package hello

import "std/nat"

theorem Divides(a, b Nat, h nat.Dvd(a, b)) nat.Dvd(a, b*3 + b) {
	exact nat.DvdAdd(nat.DvdMul(h, 3), h)
}

theorem Primes() nat.Prime(97) && !nat.Prime(91) {
	decide
}

theorem Infinite(n Nat) exists(p Nat) p >= n && nat.Prime(p) {
	exact nat.ExistsPrimeGe(n)
}

@derive(DecidableEq, Inhabited)
type Suit inductive {
	Hearts
	Spades
}

theorem Different() Suit.Hearts != Suit.Spades {
	decide
}
```

[`examples/exercises/`](../examples/exercises/) has more: textbook exercises about numbers, lists, options, sets, and orders, each proved in a few lines with the library.

Six tactics do much of the routine work:

```go
package hello

theorem Small() 2 + 3 < 10 && 7%2 == 1 {
	decide
}

theorem Linear(x, y Nat, h x < y) 2*x + 1 < 2*y {
	omega
}

theorem Simplify(x Nat) List[Nat]{x} != {} && 0 + x*1 == x {
	simp
}

theorem Search[P, Q Prop](hp P, hq Q) Q && P {
	auto
}

theorem Square(a, b Int) (a + b)^2 == a^2 + 2*a*b + b^2 {
	ring
}
```

```go
package hello

import "std/rat"

theorem Mean(x, y rat.Rat, h x < y) x < (x+y) / 2 {
	linarith
}
```

| Tactic | Proves |
|:---|:---|
| `decide` | statements about concrete values, by computing them |
| `omega` | linear arithmetic over `Nat` and `Int`, using the hypotheses |
| `ring` | equations of commutative rings, as `Int` and `Rat`, by normalizing polynomials |
| `linarith` | linear arithmetic over ordered fields, as `Rat`, using the hypotheses |
| `simp` | goals that become trivial after rewriting with known equations |
| `auto` | goals reachable by a short search over the basic tactics |

Each has variants. `simp *` rewrites with the hypotheses too, and `simp?` reports the `simp only …` call that would do, to make a proof faster and more stable. `simp` also collects like terms of sums, so `x + 1 + 1 == y + 2` becomes `x == y`, and rewrites under `forall`, `exists`, and in function literals. `auto(depth: 8)` searches deeper than the default 5, and theorems marked `@auto` are hints that it applies:

<!-- continue -->
```go
@auto
theorem Pos(n Nat) 0 < n + 1 { omega }

theorem Hinted(n Nat) 0 < n + 1 && True { auto }

theorem Twice(x, y Nat, h x == y) x + 1 + 1 == y + 2 { simp * }
```

When one of them fails, `goproof check -v` shows what it tried: the steps of `auto`, the rewrites of `simp`, and the cases of `omega`.

`simp` also knows that different constructors are never equal, and that equal constructors have equal fields. With `at h`, it simplifies a hypothesis instead of the goal:

<!-- continue -->
```go
theorem Injective(x, y Nat, xs List[Nat], h List.Cons(x, xs) == List.Cons(y, xs)) x == y {
	simp at h
	exact h
}
```

Here `h` becomes `x == y && xs == xs`, then just `x == y`.

Try automation first. When it fails, split the goal by hand with `cases`, `induction`, or a lemma, and try again on the smaller goals.

## 9. Checking a proof again

`goproof check` gives every declaration to a small trusted kernel, but the kernel runs inside a large program. To check a proof with the kernel alone, export it and give the file to `gpverify`, a separate program that contains only the kernel and a reader of the file:

```
$ goproof export -o seq.gpx .
$ gpverify seq.gpx
seq.gpx: ok, 997 records
```

The export holds the kernel's declarations of the package and of everything it imports, prelude included, and nothing else: no source code, and no tactics. `gpverify` checks each declaration again, in order. With `-axioms`, it lists the axioms a theorem depends on, and with `-show`, it prints the theorem's statement as the kernel sees it:

```
$ gpverify -axioms -show seq.gpx '"seq".DoubleTwo'
seq.gpx: ok, 997 records
"seq".DoubleTwo: none
theorem "seq".DoubleTwo : Eq[1] Nat ("seq".Double 2) 4
```

To ship a proof to someone who does not want to read it, write the statements alone, with `sorry` as their proofs, and export them too. `gpverify -expect statements.gpx seq.gpx` then checks that `seq.gpx` proves those statements, about the same definitions. [Export.md](Export.md) describes the format and the commands.

## 10. Where next

You have seen the core of Goproof: inductive types, recursive functions, `switch`, theorems, induction, rewriting, generalizing, structures, interfaces, and automation. To go further:

- **The examples** in [`examples/`](../examples/) cover every tactic and more of the language.
- **The spec**, [Language_Specification.md](Language_Specification.md), defines everything precisely. Chapter 7 lists all tactics.
- **The words**: [Terminology.md](Terminology.md) explains the terms of logic and type theory.
- **Inside the tactics**: [Tactics.md](Tactics.md) explains how they build proofs.

Some exercises, building on §6:

1. Add the rules `1 * e = e` and `e * 1 = e` to `mkTimes`, and repair `TimesEval`.
2. Add subtraction, `Minus(a, b)`, to `Expr`, `eval`, `fold`, the machine, and the compiler. Keep every theorem proved.
3. Prove that folding never makes an expression bigger: `e.fold().nodes() <= e.nodes()`. You will need a lemma for `mkPlus` and one for `mkTimes`, as in §6.4.
4. Prove that `fold` leaves no `Plus` of two numbers behind. First define a function that says so, returning `Bool`.
