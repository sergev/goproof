# M13: Robustness and CI — tasks

M13 makes runaway proofs fail cleanly, and catches regressions automatically:

```go
#eval ack(4, 2)   // error: memory limit exceeded (4GiB) in #eval
```

```
goproof check -maxmem=2GiB std/...
```

Design decisions:
- **The memory guard is an interruption.** `env.SetInterrupt(f func() error)` sets a function that the kernel's checker calls every 4096 iterations of `whnfCore` and `isDefEq`; when it returns an error, the check fails with that error. `goproof check` uses it for the memory guard; the language server (M16) will use it to cancel. Long loops in the elaborator that do not reduce (simp's rewriting, `auto`'s search, unification's postponed queue) call it too.
- **An interruption only makes checks fail.** It panics with an `*Error`, like any other kernel failure. No term is accepted because of it, so trust is unchanged.
- **The interrupt is not recorded.** It is a property of the run, not of a declaration: records, `Replay`, and the cache key do not change. A replay that is interrupted fails, and `goproof check` reports the error without storing the package.
- **CI runs on GitHub Actions**, with Linux and the minimum Go version (1.24) plus the latest stable one. It uses only the Makefile's targets, so a local `make` reproduces any CI failure.

Do the tasks in order. Each one ends with something tested.

## T1. Specification
- [ ] Spec §5 (Checking, near line 735): the option `-maxmem` and its default, and what a memory error means. Appendix B: the form of the error.
- [ ] `doc/core.asdl`: `SetInterrupt`. Validate it.
- [ ] `doc/Kernel.md`: interruption, and why it does not weaken trust.
- Done when: `TestSpecification` passes.

## T2. Interruption in the kernel
- [ ] `checker` (`kernel/check.go`): a counter of iterations of `whnfCore` and `isDefEq` (`reduce.go`, `defeq.go`); every 4096, call the interrupt function, and on an error `panic(*Error)` with it and the declaration's name.
- [ ] `Env.SetInterrupt`, used by the `Add*` calls, `Replay`, and every `TypeChecker`.
- [ ] Tests (`kernel/`):
  - a long reduction (a unary `Nat.rec` power tower) is interrupted by a function that fails after a set number of calls, and so is a non-terminating one in an inconsistent test environment;
  - a declaration that checks with no interrupt checks with one that never fails.
- Done when: the kernel tests pass, and the kernel stays under about 5k lines.

## T3. Memory guard
- [ ] Elaborator loops that do not go through the kernel call the same function: simp's rewriting, `auto`'s search, and the postponed queue in unification.
- [ ] `goproof check -maxmem=size` (with a default of 4GiB, overridden by `GOMEMLIMIT` when that is set): call `debug.SetMemoryLimit` at 90% of the limit, and use an interrupt that reads the heap size from `runtime/metrics` and fails with "memory limit exceeded (size)" when it is over the limit. Stop checking the package.
- [ ] Diagnostics: an interruption during elaboration points at the tactic (`decide`, `simp`, `omega`, `auto`) or the directive that was running. One from the kernel's final check points at the declaration.
- [ ] `examples/testdata/errors/memory.gp`: an `#eval` too large to finish (`ack(4, 2)`) and a `decide` that is too large, checked with a small `-maxmem`. Add it to `errorcheck_test.go`, which needs a way to pass the option.
- [ ] A test in `cmd/goproof` that checks a package whose elaboration allocates without bound, with a small `-maxmem`, and expects the diagnostic and exit status 1.
- Done when: a check that would have exhausted memory stops with a diagnostic naming the declaration, without `ulimit`, and `make check` passes with the default limit.

## T4. Benchmarks
- [ ] `goproof check -stats`: print the time and peak heap of each package, and the five slowest declarations, to standard error.
- [ ] A stress package in `cmd/goproof/testdata/stress/`: deep structural and well-founded recursion, large `decide` and `omega` goals, and long `simp` chains, each well within the default memory limit. Being under `testdata`, `make check` skips it.
- [ ] `cmd/goproof/bench_test.go`: `BenchmarkCheckStd`, `BenchmarkCheckExamples`, and `BenchmarkCheckStress`, cold and with no cache, reporting peak heap with `b.ReportMetric`.
- [ ] `make bench`: run them under the usual limits, with `-count=5`, into `bench.txt`.
- Done when: `make bench` runs in under a minute, and its output shows time and memory for each benchmark.

## T5. CI
- [ ] `.github/workflows/ci.yml`, on pushes to `main` and on pull requests, with Go 1.24 and stable:
  - `make lint` (gofmt, `go vet`, `goproof fmt -l examples std`);
  - `make test`, which includes the errorcheck tests, `TestExamples`, and `TestSpecification`;
  - `make check`.
- [ ] Benchmarks on pull requests: run `make bench` on the base and the head, compare them with `benchstat` (installed in CI only, not a module dependency), and report a regression of more than 20% in time or memory as a warning in the job summary. Runners are noisy, so it does not fail the job.
- [ ] Cache Go's module and build caches. Each job has a `timeout-minutes`.
- [ ] README.md: a CI badge.
- Done when: CI is green on `main`, and a pull request that breaks formatting, a test, or `make check` turns it red.

## T6. Review
- [ ] Roadmap.md: M13 done; update §1's list of gaps and §5's risk on resource exhaustion. CLAUDE.md: interruption in the description of `kernel/`, the new options, and the milestone range.
- [ ] `doc/Tutorial.md`: a short note on `-maxmem` where `#eval` and `decide` are introduced.
- [ ] `go vet ./...`, `make test`, and `make check`. Check `doc/*.asdl` with `make asdl`, and build the documents with `make -C doc`.
- Done when: all pass, CI is green on `main`, and this file's tasks are checked.
