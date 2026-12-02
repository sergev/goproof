package elab

import (
	"maps"
	"slices"

	"goproof/syntax"
)

// Suggestions for unknown names (Appendix B): "did you mean y?".

// failUndefined reports an unknown name with a suggestion from cands, if
// one is close, written after prefix, and abandons the declaration.
func (e *elab) failUndefined(pos syntax.Pos, name string, cands []string, prefix string, format string, args ...any) {
	d := e.c.errorf(pos, format, args...)
	if s := suggest(name, cands); s != "" {
		d.Notef(pos, "did you mean %s%s?", prefix, s)
	}
	e.failDiag(d)
}

// nameCandidates returns the names that a plain name may mean: locals,
// the package block, the universe block, and import names.
func (e *elab) nameCandidates() []string {
	var out []string
	for _, b := range e.scope {
		out = append(out, b.name)
	}
	out = append(out, slices.Sorted(maps.Keys(e.c.pkg.Scope))...)
	out = append(out, slices.Sorted(maps.Keys(e.c.universe))...)
	if fs := e.c.fileScopes[e.c.file]; fs != nil {
		out = append(out, slices.Sorted(maps.Keys(fs.byName))...)
	}
	return out
}

// memberCandidates returns the members and methods of the type t that
// are visible.
func (e *elab) memberCandidates(t *Object) []string {
	out := slices.Sorted(maps.Keys(t.Members))
	out = append(out, slices.Sorted(maps.Keys(e.c.pkg.Methods[t]))...)
	if u := e.c.conf.Universe; u != nil {
		out = append(out, slices.Sorted(maps.Keys(u.Methods[t]))...)
	}
	for _, p := range e.c.importsInOrder() {
		out = append(out, slices.Sorted(maps.Keys(p.Methods[t]))...)
	}
	return out
}

// suggest returns the candidate closest to name, within an edit distance
// of a third of its length, or "": names shorter than 3 get none. The
// first of equally close ones wins.
func suggest(name string, cands []string) string {
	best, bestD := "", len([]rune(name))/3+1
	for _, c := range cands {
		if c == name || c == "_" || c == "" {
			continue
		}
		if d := editDistance(name, c); d < bestD {
			best, bestD = c, d
		}
	}
	return best
}

// editDistance is the Levenshtein distance between a and b, in runes,
// with a transposition of neighbors counting as one edit.
func editDistance(a, b string) int {
	ra, rb := []rune(a), []rune(b)
	prev2 := make([]int, len(rb)+1)
	prev := make([]int, len(rb)+1)
	cur := make([]int, len(rb)+1)
	for j := range prev {
		prev[j] = j
	}
	for i := 1; i <= len(ra); i++ {
		cur[0] = i
		for j := 1; j <= len(rb); j++ {
			cost := 1
			if ra[i-1] == rb[j-1] {
				cost = 0
			}
			cur[j] = min(prev[j]+1, cur[j-1]+1, prev[j-1]+cost)
			if i > 1 && j > 1 && ra[i-1] == rb[j-2] && ra[i-2] == rb[j-1] {
				cur[j] = min(cur[j], prev2[j-2]+1)
			}
		}
		prev2, prev, cur = prev, cur, prev2
	}
	return prev[len(rb)]
}
