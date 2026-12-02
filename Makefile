# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

.PHONY: all build install test lint check golden asdl fuzz bench docs docs-pdf vscode clean

BINDIR ?= $(HOME)/.local/bin

# Limits for runs that evaluate: kernel reduction can exhaust memory.
# macOS cannot limit virtual memory (ulimit -v), so there only the timeout applies.
LIMIT = ulimit -v 4000000 2>/dev/null; timeout 600

all: build

build:
	go build -o goproof ./cmd/goproof

install: build
	install -d $(BINDIR)
	install -m 755 goproof $(BINDIR)/goproof

test:
	($(LIMIT) go test ./...)

lint:
	@out=$$(gofmt -l .); if [ -n "$$out" ]; then echo "gofmt needed:"; echo "$$out"; exit 1; fi
	go vet ./...
	@out=$$(go run ./cmd/goproof fmt -l examples std); if [ -n "$$out" ]; then echo "goproof fmt needed:"; echo "$$out"; exit 1; fi

# The end-to-end check: the standard library with no sorry, the
# examples as one package, and the ports of Theorem Proving in Lean 4.
check: build
	($(LIMIT) ./goproof check std/...)
	($(LIMIT) ./goproof check examples)
	($(LIMIT) ./goproof check examples/tpil/...)
	($(LIMIT) ./goproof check examples/exercises)

# Regenerate the golden files of the parser, formatter, and elaborator;
# review the diff.
golden:
	($(LIMIT) go test ./syntax ./format ./elab -update)

# Validate the ASDL descriptions; needs the Python package pyasdl.
asdl:
	scripts/validate_asdl.py doc/ast.asdl
	scripts/validate_asdl.py doc/grammar.asdl
	scripts/validate_asdl.py doc/core.asdl

# Run every fuzz target for FUZZTIME, with few workers and a memory cap:
# an unbounded run can exhaust the machine.
FUZZTIME ?= 3m
fuzz:
	@for pkg in $$(go list ./...); do \
		for t in $$(go test $$pkg -list '^Fuzz' | grep '^Fuzz'); do \
			echo "$$pkg $$t"; \
			out=$$( ulimit -v 3000000 2>/dev/null; GOMAXPROCS=2 GOMEMLIMIT=1GiB nice -n 19 \
				go test $$pkg -run '^$$' -fuzz "^$$t$$" -fuzztime $(FUZZTIME) -parallel 2 2>&1 ) \
				|| { echo "$$out"; exit 1; }; \
			echo "$$out" | tail -1; \
		done; \
	done

# Benchmarks of a cold check of std/..., the examples, and the stress
# package (cmd/goproof/testdata/stress), into bench.txt; compare two runs
# with benchstat (golang.org/x/perf).
bench:
	@($(LIMIT) go test ./cmd/goproof -run '^$$' -bench . -benchtime=1x -count=6 > bench.txt) || { cat bench.txt; exit 1; }
	@cat bench.txt

# docs: the SVG figures and the PDFs; docs-pdf: only the PDFs (pandoc
# with typst). The SVGs are committed, the PDFs are not.
docs:
	$(MAKE) -C doc

docs-pdf:
	$(MAKE) -C doc pdf

# The VS Code extension (editors/vscode), packaged as a .vsix; needs npm.
# Install it with: code --install-extension editors/vscode/goproof-*.vsix
vscode:
	cp LICENSE editors/vscode/LICENSE
	cd editors/vscode && npm ci --no-audit --no-fund && npx vsce package

clean:
	rm -f goproof editors/vscode/*.vsix
