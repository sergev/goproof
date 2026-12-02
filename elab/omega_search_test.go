package elab

import (
	"math/big"
	"testing"
)

// omegaProblem decodes data as facts c + Σ cᵢ·xᵢ >= 0 over nv variables,
// with small coefficients, and the bounds -b <= xᵢ <= b.
func omegaProblem(data []byte) (facts []olin, nv int, b int64) {
	if len(data) < 2 {
		return nil, 0, 0
	}
	nv = 1 + int(data[0]%3)
	b = 1 + int64(data[1]%4)
	data = data[2:]
	for v := range nv {
		lo, hi := olin{bigInt(b), make([]*big.Int, nv)}, olin{bigInt(b), make([]*big.Int, nv)}
		for i := range nv {
			lo.cs[i], hi.cs[i] = bigInt(0), bigInt(0)
		}
		lo.cs[v], hi.cs[v] = bigInt(1), bigInt(-1)
		facts = append(facts, lo, hi)
	}
	for len(data) >= nv+1 && len(facts) < 12 {
		l := olin{bigInt(int64(int8(data[0])) % 20), make([]*big.Int, nv)}
		for i := range nv {
			l.cs[i] = bigInt(int64(int8(data[1+i])) % 14)
		}
		facts = append(facts, l)
		data = data[nv+1:]
	}
	return facts, nv, b
}

// bruteForce reports whether the facts have a solution in the box.
func bruteForce(facts []olin, nv int, b int64) bool {
	xs := make([]int64, nv)
	var try func(i int) bool
	try = func(i int) bool {
		if i == nv {
			for _, f := range facts {
				s := f.c.Int64()
				for j, c := range f.cs {
					s += c.Int64() * xs[j]
				}
				if s < 0 {
					return false
				}
			}
			return true
		}
		for x := -b; x <= b; x++ {
			xs[i] = x
			if try(i + 1) {
				return true
			}
		}
		return false
	}
	return try(0)
}

// replay checks a certificate as the prelude's Check does: it reports
// whether the steps refute the facts fs, latest first, of which n are the
// original ones and m were added. Steps refer to facts by number, which
// the proof turns into positions, as here.
func replay(t *testing.T, fs []olin, n, m int, steps []ostep) bool {
	get := func(id int) olin {
		i := m - 1 - (id - n)
		if id < n {
			i = m + id
		}
		if i < len(fs) {
			return fs[i]
		}
		return olin{bigInt(0), nil}
	}
	if len(steps) == 0 {
		return len(fs) > 0 && isConst(fs[0]) && fs[0].c.Sign() < 0
	}
	s := steps[0]
	switch s.kind {
	case "comb":
		f := get(s.i).scale(s.a).add(get(s.j).scale(s.b))
		return replay(t, append([]olin{f}, fs...), n, m+1, steps[1:])
	case "tight":
		l := get(s.i)
		if s.g.Cmp(bigInt(1)) < 0 || len(l.cs) != len(s.cs) {
			return false
		}
		for i := range l.cs {
			if l.cs[i].Cmp(new(big.Int).Mul(s.g, s.cs[i])) != 0 {
				return false
			}
		}
		if l.c.Cmp(new(big.Int).Add(new(big.Int).Mul(s.g, s.c), s.g)) >= 0 {
			return false
		}
		return replay(t, append([]olin{{s.c, s.cs}}, fs...), n, m+1, steps[1:])
	case "split":
		l := olin{s.c, s.cs}
		return replay(t, append([]olin{l}, fs...), n, m+1, s.left) && replay(t, append([]olin{l.not()}, fs...), n, m+1, steps[1:])
	}
	t.Fatalf("unknown step %q", s.kind)
	return false
}

// FuzzOmega compares the search of omega with brute force on small
// problems in a box: it must refute exactly those with no solution, and
// its certificates must check.
func FuzzOmega(f *testing.F) {
	f.Add([]byte{1, 3, 255, 2, 2, 1, 254, 254}) // 2x + 2y - 1 >= 0, -2x - 2y + 1 >= 0
	f.Add([]byte{1, 3, 229, 11, 13, 45, 245, 243, 10, 7, 247, 4, 249, 9})
	f.Add([]byte{0, 2, 1, 3, 254, 253})
	f.Add([]byte{2, 1, 0, 1, 1, 1, 255, 255, 255, 255})
	f.Fuzz(func(t *testing.T, data []byte) {
		facts, nv, b := omegaProblem(data)
		if facts == nil {
			return
		}
		s := &osearch{n: len(facts), nvars: nv}
		var set []ocons
		p := &opath{}
		for i, l := range facts {
			set = append(set, s.tighten(p, ocons{l, l, i}))
		}
		steps := s.solve(p, set)
		sat := bruteForce(facts, nv, b)
		switch {
		case sat && steps != nil:
			t.Fatalf("refuted a problem with a solution: %v", data)
		case !sat && steps == nil:
			t.Fatalf("no refutation of a problem without a solution: %v", data)
		case steps != nil:
			// The kernel's list: the latest first, the originals in order.
			if !replay(t, facts, len(facts), 0, steps) {
				t.Fatalf("the certificate does not check: %v", data)
			}
		}
	})
}
