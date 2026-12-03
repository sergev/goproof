# Proof Export and the Verifier

This document describes how a checked proof leaves Goproof and is checked again outside it:
- the export format, `.gpx`;
- the command `goproof export`, which writes it;
- the standalone verifier `gpverify`, which reads it.

The kernel is described in [Kernel.md](Kernel.md), and the language in [Language_Specification.md](Language_Specification.md), cited here as "spec".

## 1. Purpose

`goproof check` elaborates source code and gives every declaration to the kernel, which checks it before adding it (spec §8.8). Only the kernel is trusted, but it runs inside a large program: the parser, the elaborator, the tactics, and the cache. To believe a check, one must believe that this program really called the kernel on what it says it did.

The export takes the rest of the program out of the question.

The elaborator talks to the kernel in two ways:
- **Queries** (`Infer`, `WHNF`, `IsDefEq`) only answer questions. A wrong answer can only make the elaborator build a term that the kernel rejects later, so queries need no trust.
- **The `Add` calls** change the environment, and the environment keeps each one as a *record*, in order (Kernel.md §8).

So the records of a package and of everything it imports are a complete certificate of it. Replaying them, in order, into an empty environment checks every declaration again.

An export file holds exactly these records, and nothing else. `gpverify` is a small program that reads one and replays it. It imports only:
- the kernel;
- the reader of the format, the package `export/`;
- the resource guard, the package `limit/`, which can only make a check fail.

It knows nothing of source code, the elaborator, or the cache.

`goproof check` is unchanged. It still checks each declaration as it is elaborated, and reports errors at source positions. The verifier gives extra assurance: in CI, and for proofs shipped without their sources.

## 2. Built-in records

Three kernel methods declare the built-in types (Kernel.md §6). Each leaves one record of its own:

| Method | Record | What its replay checks and declares |
|:---|:---|:---|
| `InitNat` | `initnat` | declares `Bool`, `Nat`, and the definitions of `Nat`'s operations, and enables literals |
| `InitString` | `initstring` | checks the prelude's `List`, `Char`, `Char.OfNat`, `String`, and `String.Mk`, and enables string literals |
| `AddQuot` | `quot` | checks the prelude's `Eq` and `Eq.Refl`, and declares `Quot`, `Quot.Mk`, `Quot.Lift`, `Quot.Ind`, and `Quot.Sound` |

`InitNat` records only `initnat`, not the inductive types and definitions it adds inside. Replaying it runs `InitNat` itself.

So a sequence of records rebuilds the whole environment, prelude included. The first record of an export is `initnat`. `initstring` and `quot` come where `LoadPrelude` ran them: `initstring` after the types it checks, and `quot` after `Eq` and before `funext.gp`. Each is accepted once, and only where its checks pass.

## 3. The format

An export is a UTF-8 text file. It has one item per line, separated by `\n`, with fields separated by single spaces. The extension is `.gpx`.

### 3.1 Lines

```
File      = Header { Entry | Record } .
Header    = "goproof-export 1" .
Entry     = index Item .
Item      = "name" string string { string }
          | "zero" | "succ" index | "max" index index | "imax" index index | "param" string
          | "bvar" int | "sort" index | "const" index { index } | "app" index index
          | "lam" info string index index | "pi" info string index index
          | "let" string index index index
          | "nat" int | "str" string | "proj" index int index .
info      = "d" | "i" | "s" .
Record    = "axiom" index index { string }
          | "def" index index index { string }
          | "theorem" index index index { string }
          | "inductive" int int { string } { IndType }
          | "initnat" | "initstring" | "quot" .
IndType   = "type" index index int { Ctor } .
Ctor      = "ctor" index index .
```

- **Strings** are quoted as Go quotes them (`strconv.Quote`): `"std/prelude"`, `"x₁"`.
- **Numbers** (`index` and `int`) are decimal, with no sign and no leading zeros, and fit in 63 bits. A natural number literal (`nat`) has any number of digits.
- **Entries** are numbered from 0 in their order of appearance. An entry starts with its own number, which must be the number of entries before it. So every entry has a number, and every reference to one is unambiguous and points backwards.
- **Records** are not numbered.

### 3.2 Entries

There are three kinds of entry: names, levels, and terms. A reference must point to an entry of the expected kind.

| Entry | Meaning | Fields |
|:---|:---|:---|
| `name` | a name (spec §8.9) | the package path, possibly `""`, then one or more parts, each without `.` or `"` |
| `zero`, `succ`, `max`, `imax` | a universe level | the levels it is built from |
| `param` | a level parameter | its name |
| `bvar` | a bound variable | its de Bruijn index |
| `sort` | `Sort(ℓ)` | a level |
| `const` | a constant | a name, then its levels |
| `app` | an application `f a` | two terms |
| `lam`, `pi` | `λ(x : A). b` and `Π(x : A). b` | the binder info (`d` default, `i` implicit, `s` instance-implicit), the binder name, the domain, and the body |
| `let` | `let x : A := v; b` | the name, the type, the value, and the body |
| `nat`, `str` | a literal | its value |
| `proj` | the field `i` of a structure value | the structure's name, the field index from 0, and the value |

There are no free variables and no metavariables: every term of a record is closed.

### 3.3 Records

Records come in the order in which the environment added them. Each entry comes before its first use, so a writer can write record after record.

| Record | Fields |
|:---|:---|
| `axiom` | name, type, then the level parameters |
| `def` | name, type, value, then the level parameters |
| `theorem` | name, statement, proof, then the level parameters |
| `inductive` | the number of parameters and of types, then the level parameters; then, for each type, a line `type` with its name, its type, and its number of constructors, followed by one line `ctor` per constructor, with its name and type |
| `initnat`, `initstring`, `quot` | none |

### 3.4 What is left out

An export holds nothing from the elaborator: no source positions, names in scope, namespaces, methods, instances, `@simp` or `@auto` sets, or output of directives. The constants that the kernel generates itself have no record either: an eliminator `T.Rec`, a constructor, or a quotient primitive. Replaying the record of their group or built-in declares them.

### 3.5 Sharing

Terms are shared heavily, as the tuples of `BRecOn` show. The writer gives each distinct name, level, and term one entry, comparing them by structure, binder names included, since they are written. Equal terms are written once, however they were shared in memory, so two exports of the same records are the same bytes.

The export of `std/...` and the examples, about 2,000 records, is 2.6 MB in 116,000 lines. Writing it takes 0.15 s, reading it 0.04 s, and replaying its records 2 s.

### 3.6 An example

Take a package `two` with two declarations:

```go
package two

func Double(n Nat) Nat { n + n }

theorem DoubleTwo() Double(2) == 4 { rfl }
```

Its export begins with the prelude: `initnat`, then thousands of entries and records, with `initstring` and `quot` among them. Then come the package's own entries and two records.

Below, the comments after `--` are not part of the format. The numbers before 9000 are entries of the prelude, and they are made up for this example:

```
goproof-export 1
0 name "std/prelude" "Nat"
1 const 0                          -- Nat
2 zero
3 succ 2                           -- the level 1
initnat
…
12 name "std/prelude" "Nat" "Add"
13 const 12                        -- Nat.Add
…
400 name "std/prelude" "Eq"
401 const 400 3                    -- Eq.{1}
402 name "std/prelude" "Eq" "Refl"
403 const 402 3                    -- Eq.Refl.{1}
…
9000 name "two" "Double"
9001 pi d "n" 1 1                  -- Π(n : Nat). Nat
9002 bvar 0
9003 app 13 9002
9004 app 9003 9002                 -- Nat.Add n n
9005 lam d "n" 1 9004
def 9000 9001 9005
9006 name "two" "DoubleTwo"
9007 const 9000
9008 nat 2
9009 app 9007 9008                 -- Double 2
9010 app 401 1
9011 app 9010 9009
9012 nat 4
9013 app 9011 9012                 -- Eq.{1} Nat (Double 2) 4
9014 app 403 1
9015 app 9014 9009                 -- Eq.Refl.{1} Nat (Double 2)
theorem 9006 9013 9015
```

## 4. The reader

The package `export/` has a writer, `Write(w, records)`, and a reader, `Read(r) ([]kernel.Record, error)`. It imports only `kernel/`.

The reader is trusted, so it is short, and it does one thing: it turns lines into records, with the kernel's exported constructors.
- It checks the syntax of §3: the header, the numbering of entries, the kinds of the entries referred to, the range of every index, and the fields of each record. It rejects anything else, with the line number.
- It does not check that terms are well-typed, that names are fresh, or that records come in a sensible order. Replaying them checks that.

What the reader could get wrong is limited. A record it builds wrongly is still checked by the kernel; it could only make the verifier check something other than the file. The writer is not trusted, since the reader reads whatever it wrote.

## 5. `goproof export`

```
goproof export [-o file] [-cache=false] [-maxmem=size] [-timeout=duration] packages
```

- **Checking.** It checks its arguments as `goproof check` does, from the cache when it is up to date: directories, trees `dir/...`, or files that form one package. Then it writes the environment's records: the prelude's, then those of every package checked, in the order they were checked, which puts each package after its imports.
- **Output.** It writes to `-o file`, or to standard output.
- **Refusal.** If any package has an error, or was stopped by a limit, nothing is written.
- **`sorry`.** A `sorry` is exported, as the prelude's axiom `SorryAx`, with the usual warning; `gpverify -axioms` lists it.
- **Exit status.** 0 on success, 1 if a package has errors, and 2 for a bad command line.

## 6. `gpverify`

```
gpverify [-axioms] [-show] [-expect ref.gpx] [-maxmem=size] [-timeout=duration] file.gpx [names]
```

### 6.1 Replaying

The verifier reads the file, then replays every record, in order, into a new environment. It stops at the first rejection, and prints the declaration's name and the kernel's message, as `file.gpx: rejected: "p".T: value has the wrong type`, followed by the term and the types that differ; a built-in record is named by its number and kind, as `record 2 (quot)`. On success it prints one line, `file.gpx: ok, N records`, and goes on to the options.

`-maxmem` and `-timeout` work as in `goproof check`: the memory limit is 4GiB by default, and the time limit applies to each record. A limit can only make the verifier fail.

Names on the command line are written as the kernel prints them, `"std/nat".GcdComm`. An unknown name is an error.

### 6.2 Options

- **`-axioms`** lists, for each named declaration, the axioms it depends on, through the types and values of every declaration it uses, as `#axioms` does (spec §6.11): one line per name, `"p".T: "std/logic".Propext "std/prelude".Quot.Sound`, or `"p".T: none`.
  - With no names, it lists every axiom the file declares, `Quot.Sound` included, one per line.
  - The verifier has its own copy of this walk, since it does not import the elaborator.
- **`-show`** prints each named declaration in the kernel's core notation of spec §8.1:
  - its kind, name, and level parameters;
  - its type;
  - the value of a definition, and the constructors of an inductive type, but not the proof of a theorem.

  Names are printed with their package, except those of `std/prelude`. The notation is the kernel's own printer, not the elaborator's, so what was proved can be read without trusting the elaborator.
- **`-expect ref.gpx`** compares the file with a reference export, which is replayed too. Every declaration of the reference must be in the file, with the same kind and level parameters, and:
  - a theorem must have the same statement; its proof may differ;
  - every other declaration must be the same: the type and value of a definition, the type of an axiom, and the types and constructors of an inductive group.

  All comparisons are up to binder names. Each difference is a line, as `file.gpx: "p".T: a different statement`; with none, the verifier prints `file.gpx: as ref.gpx`. The file may declare more than the reference. The usual reference is the export of a file of statements, whose proofs are `sorry`. `gpverify -expect` then shows that the real proofs prove those statements, about the same definitions.

### 6.3 Exit status

0 if every record is accepted, and every comparison of `-expect` holds. 1 if a record is rejected, a comparison fails, or a name is unknown. 2 for a bad command line, or a file that cannot be read or is malformed.

### 6.4 In the build

`make verify` exports what `make check` checks (`std/...`, the examples, the exercises, and the ports of Theorem Proving in Lean 4) into `.verify/`, and runs `gpverify` on each file; CI runs it after `make check`. The tests of `cmd/gpverify` verify the export of `std/...` and the examples, find for each package of `std/` the axioms that the elaborator finds, and check that tampered exports are rejected at the right declaration (`tamper_test.go`): a changed proof or statement, records out of order, a name declared twice, built-in records out of place, generated constants declared by hand, a non-positive type, and `Type : Type`.

## 7. What is trusted

A successful `gpverify` shows that the kernel accepts every record of the file, in order. To conclude that a theorem is proved, one trusts:

1. **the kernel**, as for `goproof check`;
2. **the reader** of `export/`, which turns the file into the records the kernel checks;
3. **the axioms** that `-axioms` lists, `SorryAx` among them if a proof used `sorry`;
4. **the meaning of the statement.** An export carries its own prelude and definitions, and they are not trusted either. A statement means what the export's definitions say: what `-show` prints, or what `-expect` compares with a reference.

Nothing else is trusted: not the elaborator, the tactics, the cache, or `goproof export` itself. A bug in any of them can only produce a file that the verifier rejects, or one whose statements say something else, which `-show` and `-expect` reveal.
