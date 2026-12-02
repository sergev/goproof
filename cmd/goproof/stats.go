package main

import (
	"cmp"
	"fmt"
	"io"
	"slices"
	"text/tabwriter"
	"time"

	"goproof/syntax"
)

// stats collects the time and memory of a check, for -stats.
type stats struct {
	pkgs  []pkgStat
	decls []declStat
}

type pkgStat struct {
	name   string
	time   time.Duration
	peak   int64 // the largest live heap the guard saw
	cached bool
}

type declStat struct {
	pos  syntax.Pos
	name string
	time time.Duration
}

func (s *stats) decl(pos syntax.Pos, name string, d time.Duration) {
	s.decls = append(s.decls, declStat{pos, name, d})
}

// print writes the packages, and the five slowest declarations.
func (s *stats) print(w io.Writer, fset *syntax.FileSet) {
	tw := tabwriter.NewWriter(w, 0, 8, 2, ' ', 0)
	fmt.Fprintln(tw, "package\ttime\tpeak heap")
	var total time.Duration
	for _, p := range s.pkgs {
		name := p.name
		if p.cached {
			name += " (cached)"
		}
		fmt.Fprintf(tw, "%s\t%s\t%s\n", name, ms(p.time), mib(p.peak))
		total += p.time
	}
	fmt.Fprintf(tw, "total\t%s\n", ms(total))
	tw.Flush()
	slices.SortStableFunc(s.decls, func(a, b declStat) int { return cmp.Compare(b.time, a.time) })
	if len(s.decls) > 0 {
		fmt.Fprintln(w, "slowest declarations:")
	}
	tw = tabwriter.NewWriter(w, 0, 8, 2, ' ', 0)
	for _, d := range s.decls[:min(5, len(s.decls))] {
		fmt.Fprintf(tw, "  %s\t%s\t%s\n", ms(d.time), fset.Position(d.pos), d.name)
	}
	tw.Flush()
}

func ms(d time.Duration) string { return fmt.Sprintf("%.0fms", d.Seconds()*1000) }

func mib(n int64) string { return fmt.Sprintf("%.0fMiB", float64(n)/(1<<20)) }
