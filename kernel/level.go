package kernel

import (
	"fmt"
	"slices"
)

// levelKind orders the kinds of levels; normalization sorts by it.
type levelKind uint8

const (
	lZero levelKind = iota
	lSucc
	lMax
	lIMax
	lParam
)

// Level is a universe level (spec §8.1). Levels are immutable.
type Level struct {
	kind levelKind
	a, b *Level // lSucc: a; lMax, lIMax: a, b
	name string // lParam
	hash uint64
}

var levelZero = &Level{kind: lZero, hash: 17}

// LZero returns the level 0.
func LZero() *Level { return levelZero }

// LSucc returns l+1.
func LSucc(l *Level) *Level {
	return &Level{kind: lSucc, a: l, hash: mix(l.hash, 31)}
}

// LMax returns max(a, b).
func LMax(a, b *Level) *Level {
	return &Level{kind: lMax, a: a, b: b, hash: mix(mix(a.hash, b.hash), 37)}
}

// LIMax returns imax(a, b), which is 0 if b is 0 and max(a, b) otherwise.
func LIMax(a, b *Level) *Level {
	return &Level{kind: lIMax, a: a, b: b, hash: mix(mix(a.hash, b.hash), 41)}
}

// LParam returns the level parameter with the given name.
func LParam(name string) *Level {
	return &Level{kind: lParam, name: name, hash: mix(hashString(name), 43)}
}

// LNum returns the explicit level n.
func LNum(n int) *Level { return succN(levelZero, n) }

func succN(l *Level, n int) *Level {
	for range n {
		l = LSucc(l)
	}
	return l
}

// toOffset splits l into a base that is not a successor and an offset.
func (l *Level) toOffset() (*Level, int) {
	n := 0
	for l.kind == lSucc {
		l = l.a
		n++
	}
	return l, n
}

// isExplicit reports whether l is a numeral 0+k.
func (l *Level) isExplicit() bool {
	base, _ := l.toOffset()
	return base.kind == lZero
}

// isNotZero reports whether l is nonzero for every value of its parameters.
func (l *Level) isNotZero() bool {
	switch l.kind {
	case lSucc:
		return true
	case lMax:
		return l.a.isNotZero() || l.b.isNotZero()
	case lIMax:
		return l.b.isNotZero()
	}
	return false
}

func (l *Level) String() string {
	base, n := l.toOffset()
	var s string
	switch base.kind {
	case lZero:
		return fmt.Sprint(n)
	case lParam:
		s = base.name
	case lMax:
		s = "max(" + base.a.String() + ", " + base.b.String() + ")"
	case lIMax:
		s = "imax(" + base.a.String() + ", " + base.b.String() + ")"
	}
	if n > 0 {
		s = fmt.Sprintf("%s+%d", s, n)
	}
	return s
}

// levelEqual reports whether a and b are structurally equal.
func levelEqual(a, b *Level) bool {
	if a == b {
		return true
	}
	if a.hash != b.hash || a.kind != b.kind {
		return false
	}
	switch a.kind {
	case lZero:
		return true
	case lSucc:
		return levelEqual(a.a, b.a)
	case lMax, lIMax:
		return levelEqual(a.a, b.a) && levelEqual(a.b, b.b)
	}
	return a.name == b.name
}

// mkMax builds max(a, b), simplifying trivial cases as Lean 4 does.
func mkMax(a, b *Level) *Level {
	if a.isExplicit() && b.isExplicit() {
		_, na := a.toOffset()
		_, nb := b.toOffset()
		if na >= nb {
			return a
		}
		return b
	}
	switch {
	case levelEqual(a, b), b.kind == lZero:
		return a
	case a.kind == lZero:
		return b
	case b.kind == lMax && (levelEqual(b.a, a) || levelEqual(b.b, a)):
		return b
	}
	ba, na := a.toOffset()
	bb, nb := b.toOffset()
	if levelEqual(ba, bb) {
		if na > nb {
			return a
		}
		return b
	}
	return LMax(a, b)
}

// mkIMax builds imax(a, b), simplifying trivial cases as Lean 4 does.
func mkIMax(a, b *Level) *Level {
	switch {
	case b.isNotZero():
		return mkMax(a, b)
	case b.kind == lZero:
		return b
	case a.kind == lZero, levelEqual(a, b):
		return b
	}
	return LIMax(a, b)
}

// normLess is the total order on normalized levels used by normalize.
func normLess(a, b *Level) bool {
	if a == b {
		return false
	}
	ba, na := a.toOffset()
	bb, nb := b.toOffset()
	if levelEqual(ba, bb) {
		return na < nb
	}
	if ba.kind != bb.kind {
		return ba.kind < bb.kind
	}
	switch ba.kind {
	case lParam:
		return ba.name < bb.name
	case lMax, lIMax:
		if !levelEqual(ba.a, bb.a) {
			return normLess(ba.a, bb.a)
		}
		return normLess(ba.b, bb.b)
	}
	return false
}

func pushMaxArgs(l *Level, out []*Level) []*Level {
	if l.kind == lMax {
		return pushMaxArgs(l.b, pushMaxArgs(l.a, out))
	}
	return append(out, l)
}

// normalize puts l into the normal form of the Lean 4 kernel: a sorted
// maximum without redundant arguments, with successors pushed inside.
func normalize(l *Level) *Level {
	r, k := l.toOffset()
	switch r.kind {
	case lZero, lParam:
		return l
	case lIMax:
		m := mkIMax(normalize(r.a), normalize(r.b))
		if m.kind != lIMax {
			// Simplified to a max or an argument: normalize that.
			return normalize(succN(m, k))
		}
		return succN(m, k)
	}
	var args []*Level
	for _, a := range pushMaxArgs(r, nil) {
		args = pushMaxArgs(normalize(a), args)
	}
	slices.SortStableFunc(args, func(x, y *Level) int {
		switch {
		case normLess(x, y):
			return -1
		case normLess(y, x):
			return 1
		}
		return 0
	})
	i := 0
	if args[i].isExplicit() {
		for i+1 < len(args) && args[i+1].isExplicit() {
			i++
		}
		// The largest explicit level k is redundant if some other
		// argument has offset at least k.
		_, n := args[i].toOffset()
		for _, a := range args[i+1:] {
			if _, m := a.toOffset(); m >= n {
				i++
				break
			}
		}
	}
	res := []*Level{args[i]}
	prev, prevN := args[i].toOffset()
	for _, a := range args[i+1:] {
		cur, curN := a.toOffset()
		if levelEqual(prev, cur) {
			if prevN < curN {
				prevN = curN
				res[len(res)-1] = a
			}
		} else {
			prev, prevN = cur, curN
			res = append(res, a)
		}
	}
	out := succN(res[len(res)-1], k)
	for j := len(res) - 2; j >= 0; j-- {
		out = mkMax(succN(res[j], k), out)
	}
	return out
}

// levelEquiv reports whether a and b denote the same level for every
// value of the parameters. Like Lean's, the check is sound but incomplete.
func levelEquiv(a, b *Level) bool {
	return levelEqual(a, b) || levelEqual(normalize(a), normalize(b))
}

// levelGeq reports whether a ≥ b for every value of the parameters.
// The check is sound but incomplete.
func levelGeq(a, b *Level) bool {
	return levelGeqCore(normalize(a), normalize(b))
}

func levelGeqCore(a, b *Level) bool {
	if levelEqual(a, b) || b.kind == lZero {
		return true
	}
	if b.kind == lMax {
		return levelGeq(a, b.a) && levelGeq(a, b.b)
	}
	if a.kind == lMax && (levelGeq(a.a, b) || levelGeq(a.b, b)) {
		return true
	}
	if b.kind == lIMax {
		return levelGeq(a, b.a) && levelGeq(a, b.b)
	}
	if a.kind == lIMax {
		return levelGeq(a.b, b)
	}
	ba, na := a.toOffset()
	bb, nb := b.toOffset()
	if levelEqual(ba, bb) || ba.kind == lZero {
		return na >= nb
	}
	if na == nb && na > 0 {
		return levelGeq(ba, bb)
	}
	return false
}

// instantiateLevel replaces the parameters named in params by args.
func instantiateLevel(l *Level, params []string, args []*Level) *Level {
	switch l.kind {
	case lZero:
		return l
	case lSucc:
		return LSucc(instantiateLevel(l.a, params, args))
	case lMax:
		return mkMax(instantiateLevel(l.a, params, args), instantiateLevel(l.b, params, args))
	case lIMax:
		return mkIMax(instantiateLevel(l.a, params, args), instantiateLevel(l.b, params, args))
	}
	if i := slices.Index(params, l.name); i >= 0 {
		return args[i]
	}
	return l
}

// undeclaredParam returns a parameter of l that is not in params.
func undeclaredParam(l *Level, params []string) (string, bool) {
	switch l.kind {
	case lSucc:
		return undeclaredParam(l.a, params)
	case lMax, lIMax:
		if n, ok := undeclaredParam(l.a, params); ok {
			return n, ok
		}
		return undeclaredParam(l.b, params)
	case lParam:
		if !slices.Contains(params, l.name) {
			return l.name, true
		}
	}
	return "", false
}

func mix(h, x uint64) uint64 {
	h ^= x + 0x9e3779b97f4a7c15 + (h << 6) + (h >> 2)
	return h
}

func hashString(s string) uint64 {
	h := uint64(14695981039346656037)
	for i := 0; i < len(s); i++ {
		h ^= uint64(s[i])
		h *= 1099511628211
	}
	return h
}
