package syntax

import (
	"fmt"
	"os"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// tstr renders tactics compactly, for tests.
func tstr(ts []Tactic) string {
	var out []string
	for _, t := range ts {
		out = append(out, tacStr(t))
	}
	return strings.Join(out, "; ")
}

func at(l *Location) string {
	switch {
	case l == nil:
		return ""
	case l.All:
		return " at *"
	}
	var items []string
	for _, it := range l.Items {
		if it.Name == nil {
			items = append(items, "|-")
		} else {
			items = append(items, it.Name.Name)
		}
	}
	return " at " + strings.Join(items, ", ")
}

func caseBlockStr(b *CaseBlock) string {
	if b == nil {
		return ""
	}
	var cs []string
	for _, c := range b.Cases {
		switch c := c.(type) {
		case *CtorCase:
			cs = append(cs, "case "+c.Ctor.Name+"("+idents(c.Names)+"): "+tstr(c.Body))
		case *DefaultCase:
			cs = append(cs, "default: "+tstr(c.Body))
		}
	}
	return " {" + strings.Join(cs, " | ") + "}"
}

func tacStr(t Tactic) string {
	switch t := t.(type) {
	case *Local:
		return "local " + str(t.Decl)
	case *Intro:
		var ps []string
		for _, p := range t.Patterns {
			ps = append(ps, str(p))
		}
		return "intro " + strings.Join(ps, ", ")
	case *Exact:
		return "exact " + str(t.E)
	case *Apply:
		return "apply " + str(t.E)
	case *Show:
		return "show " + str(t.E)
	case *Rewrite:
		var rs []string
		for _, r := range t.Rules {
			s := str(r.Rule)
			if r.Reverse {
				s = "<-" + s
			}
			rs = append(rs, s)
		}
		return "rewrite " + strings.Join(rs, ", ") + at(t.At)
	case *ExistsTactic:
		return "exists " + exprs(t.Witnesses)
	case *Unfold:
		var ns []string
		for _, n := range t.Names {
			ns = append(ns, str(n))
		}
		return "unfold " + strings.Join(ns, ", ") + at(t.At)
	case *Revert:
		return "revert " + idents(t.Names)
	case *Clear:
		return "clear " + idents(t.Names)
	case *Rename:
		return "rename " + t.Old.Name + " as " + t.New.Name
	case *Specialize:
		return "specialize " + str(t.App)
	case *Generalize:
		s := "generalize " + str(t.E) + " == " + t.Var.Name
		if t.Hyp != nil {
			s += " as " + t.Hyp.Name
		}
		return s
	case *Subst:
		return "subst " + t.Name.Name
	case *Injection:
		s := "injection " + t.Hyp.Name
		if t.Names != nil {
			s += " as " + idents(t.Names)
		}
		return s
	case *Funext:
		return strings.TrimSpace("funext " + idents(t.Names))
	case *Cases:
		return "cases " + str(t.E) + caseBlockStr(t.Block)
	case *Induction:
		s := "induction " + t.Var.Name
		if t.Using != nil {
			s += " using " + str(t.Using)
		}
		if t.Generalizing != nil {
			s += " generalizing " + idents(t.Generalizing)
		}
		return s + caseBlockStr(t.Block)
	case *Calc:
		var ss []string
		for _, s := range t.Steps {
			ss = append(ss, str(s.Relation)+" : "+str(s.Proof))
		}
		return "calc {" + strings.Join(ss, "; ") + "}"
	case *Focus:
		return "{" + tstr(t.Block.Tactics) + "}"
	case *Try:
		s := "try {" + tstr(t.Block.Tactics) + "}"
		if t.OrElse != nil {
			s += " else " + tacStr(t.OrElse)
		}
		return s
	case *For:
		return "for {" + tstr(t.Block.Tactics) + "}"
	case *All:
		return "all {" + tstr(t.Block.Tactics) + "}"
	case *Linarith:
		return strings.TrimSpace("linarith " + exprs(t.Facts))
	case *Auto:
		s := "auto"
		if t.Options != nil {
			var os []string
			for _, o := range t.Options {
				os = append(os, o.Key.Name+": "+str(o.Value))
			}
			s += "(" + strings.Join(os, ", ") + ")"
		}
		if t.Lemmas != nil {
			s += " " + exprs(t.Lemmas)
		}
		return s
	case *Simp:
		s := "simp"
		if t.Suggest {
			s += "?"
		}
		if t.Only {
			s += " only"
		}
		var items []string
		if t.Star.IsValid() {
			items = append(items, "*")
		}
		for _, x := range t.Lemmas {
			items = append(items, str(x))
		}
		if items != nil {
			s += " " + strings.Join(items, ", ")
		}
		return s + at(t.At)
	}
	return strings.ToLower(strings.TrimPrefix(fmt.Sprintf("%T", t), "*syntax."))
}

func parseTactics(src string) ([]Tactic, string) {
	fset := NewFileSet()
	f, errs := ParseFile(fset, "x.gp", []byte("package p\ntheorem T() P {\n"+src+"\n}\n"))
	var msgs []string
	for _, e := range errs {
		p := fset.Position(e.Pos)
		msgs = append(msgs, fmt.Sprintf("%d:%d: %s", p.Line-2, p.Column, e.Msg))
	}
	if len(msgs) > 0 {
		return nil, strings.Join(msgs, "; ")
	}
	return f.Decls[0].(*TheoremDecl).Body.Tactics, ""
}

func TestTactics(t *testing.T) {
	tests := []struct{ src, want string }{
		{"intro", "intro "},
		{"intro x, y, {z, hz}", "intro x, y, {z, hz}"},
		{"exact Eq.Symm(h)", "exact Eq.Symm(h)"},
		{"exact Point{1, 2}", "exact Point{1, 2}"},
		{"apply LeTrans", "apply LeTrans"},
		{"rfl", "rfl"},
		{"rewrite h1, <-h2", "rewrite h1, <-h2"},
		{"rewrite h at h3, h4", "rewrite h at h3, h4"},
		{"rewrite ← AddComm(a, b)", "rewrite <-AddComm(a, b)"},
		{"show a + 0 == a", "show ((a + 0) == a)"},
		{"constructor; left; right", "constructor; left; right"},
		{"exists 3, h", "exists 3, h"},
		{"assumption; contradiction; exfalso", "assumption; contradiction; exfalso"},
		{"unfold f, List.append", "unfold f, List.append"},
		{"unfold add at h", "unfold add at h"},
		{"revert x, h", "revert x, h"},
		{"sorry", "sortytactic"},
		{"decide; omega", "decide; omega"},
		{"simp", "simp"},
		{"simp add, h", "simp add, h"},
		{"simp only add", "simp only add"},
		{"simp at h", "simp at h"},
		{"simp only f at h", "simp only f at h"},
		{"auto", "auto"},
		{"auto f, h", "auto f, h"},
		// M17 (§7.8).
		{"simp *", "simp *"},
		{"simp *, h", "simp *, h"},
		{"simp f, * at h", "simp *, f at h"},
		{"simp only *\nrfl", "simp only *; rfl"},
		{"simp?", "simp?"},
		{"simp? only f at *", "simp? only f at *"},
		{"ring; linarith", "ring; linarith"},
		{"linarith h1, Foo(h2)", "linarith h1, Foo(h2)"},
		{"auto(depth: 8)", "auto(depth: 8)"},
		{"auto(depth: 8,) f, g", "auto(depth: 8) f, g"},
		{"auto (h)", "auto [h]"},
		{"auto (f)(x), g", "auto [f](x), g"},
		// Locations (§7.8).
		{"simp at *", "simp at *"},
		{"simp at h, |-", "simp at h, |-"},
		{"rewrite h at |-, h2", "rewrite h at |-, h2"},
		{"unfold f at *", "unfold f at *"},
		// Context and equation tactics (§7.4).
		{"clear h1, h2", "clear h1, h2"},
		{"rename x as y", "rename x as y"},
		{"specialize h(3, x)", "specialize h(3, x)"},
		{"generalize f(x) + 1 == y", "generalize (f(x) + 1) == y"},
		{"generalize f(x) == y as hy", "generalize f(x) == y as hy"},
		{"subst h", "subst h"},
		{"injection h", "injection h"},
		{"injection h as h1, h2", "injection h as h1, h2"},
		{"funext", "funext"},
		{"funext x, y", "funext x, y"},
		{"trace", "trace"},
		// Local definitions (§7.3), even when a name is a tactic name.
		{"h := LeTrans(h1, h2)", "local h := LeTrans(h1, h2)"},
		{"var h a <= c = LeTrans(h1, h2)", "local var h (a <= c) = LeTrans(h1, h2)"},
		{"n, hn := hex", "local n, hn := hex"},
		{"rfl := 1", "local rfl := 1"},
		{"var h P = proof { exact x }", "local var h P = <*syntax.ProofExpr>"},
		// Case analysis and induction (§7.5).
		{"cases h", "cases h"},
		{"cases h {\ncase Inl(ha): exact ha\ncase Inr(hb): exact hb\n}",
			"cases h {case Inl(ha): exact ha | case Inr(hb): exact hb}"},
		{"cases f(x) {\ndefault: rfl\n}", "cases f(x) {default: rfl}"},
		{"induction n generalizing m {\ncase Zero:        rfl\ncase Succ(k, ih):\n\tunfold add\n\trewrite ih\n}",
			"induction n generalizing m {case Zero(): rfl | case Succ(k, ih): unfold add; rewrite ih}"},
		{"induction n using StrongRec {\ncase step(n, ih): omega\n}",
			"induction n using StrongRec {case step(n, ih): omega}"},
		{"induction n using Rec[motive: P] generalizing m", "induction n using Rec[motive: P] generalizing m"},
		{"induction xs {\ncase Cons(_, t, ih): rfl\ncase Nil(): rfl\n}",
			"induction xs {case Cons(_, t, ih): rfl | case Nil(): rfl}"},
		// Calculations (§7.6).
		{"calc {\n\ta + 0 == a       : AddZero(a)\n\t_     <= a + b   : LeAddRight(a, b)\n}",
			"calc {((a + 0) == a) : AddZero(a); (_ <= (a + b)) : LeAddRight(a, b)}"},
		// Combinators (§7.7).
		{"constructor\n{ exact ha }\n{ exact hb }", "constructor; {exact ha}; {exact hb}"},
		{"cases h\nall { simp }", "cases h; all {simp}"},
		{"try { rfl }", "try {rfl}"},
		{"try { rfl } else { simp add }", "try {rfl} else {simp add}"},
		{"try { rfl } else try { omega } else { sorry }", "try {rfl} else try {omega} else {sortytactic}"},
		{"for { rewrite h }", "for {rewrite h}"},
		{"", ""},
	}
	for _, tt := range tests {
		ts, errs := parseTactics(tt.src)
		if errs != "" {
			t.Errorf("%q: %s", tt.src, errs)
			continue
		}
		want := strings.ReplaceAll(tt.want, "sortytactic", "sorrytactic")
		if got := tstr(ts); got != want {
			t.Errorf("%q:\ngot  %s\nwant %s", tt.src, got, want)
		}
	}
}

func TestTacticErrors(t *testing.T) {
	tests := []struct{ src, want string }{
		{"frobnicate", "1:1: unknown tactic frobnicate"},
		{"rfl rfl", "1:5: unexpected name rfl, expected newline or ; after tactic"},
		{"1 + 1", "1:1: unexpected literal 1, expected tactic"},
		{"try { rfl } else rfl", "1:18: unexpected name rfl, expected { or try after else"},
		{"induction f(x)", "1:12: unexpected (, expected newline or ; after tactic"},
		{"cases h { case : rfl }", "1:16: unexpected :, expected name"},
		{"calc { a == b }", "1:15: unexpected }, expected :"},
		{"h, := e", "1:4: unexpected :=, expected name"},
		{"simp at | -", "1:11: unexpected -, expected |- or a hypothesis"},
		{"simp at h,", "2:1: unexpected }, expected name"},
		{"rename x y", "1:10: unexpected name y, expected as"},
		{"generalize f(x)", "1:12: generalize needs e == x, with a new name x"},
		{"generalize x == f(y)", "1:12: generalize needs e == x, with a new name x"},
		{"injection h as", "1:15: unexpected newline, expected name"},
		{"simp *, *", "1:9: * given twice in simp"},
		{"simp * f", "1:8: unexpected name f, expected newline or ; after tactic"},
		{"simp f *", "2:1: unexpected }, expected expression"},
		{"auto(width: 3)", "1:6: unknown option width of auto"},
		{"auto(depth: 3, depth: 4)", "1:16: option depth of auto given twice"},
		{"auto(depth 3)", "1:12: unexpected literal 3, expected )"},
		{"simp ?", "1:6: invalid character U+003F '?'"},
	}
	for _, tt := range tests {
		_, errs := parseTactics(tt.src)
		if errs != tt.want {
			t.Errorf("%q:\ngot  %s\nwant %s", tt.src, errs, tt.want)
		}
	}
}

// TestTacticNames checks that TacticNames are the tactics that tactic
// parses: each is known, and no other name is.
func TestTacticNames(t *testing.T) {
	if !slices.IsSorted(TacticNames) {
		t.Errorf("TacticNames is not sorted")
	}
	parse := func(name string) []*Error {
		_, errs := ParseFile(NewFileSet(), "t.gp", []byte("package p\n\ntheorem T() True {\n\t"+name+"\n}\n"))
		return errs
	}
	unknown := func(errs []*Error) bool {
		return slices.ContainsFunc(errs, func(e *Error) bool { return strings.Contains(e.Msg, "unknown tactic") })
	}
	for _, name := range TacticNames {
		if unknown(parse(name)) {
			t.Errorf("%s is not a tactic", name)
		}
	}
	if !unknown(parse("nosuchtactic")) {
		t.Errorf("nosuchtactic is a tactic")
	}
	// Every name in the parser's switch is listed.
	src, err := os.ReadFile("tactic.go")
	if err != nil {
		t.Fatal(err)
	}
	body := string(src[strings.Index(string(src), "\tname := p.lit\n"):])
	for _, m := range regexp.MustCompile(`\n\tcase ("[a-z?]+"(, "[a-z?]+")*):`).FindAllStringSubmatch(body, -1) {
		for _, name := range strings.Split(m[1], ", ") {
			if name = strings.Trim(name, `"`); !slices.Contains(TacticNames, name) {
				t.Errorf("tactic %s is not in TacticNames", name)
			}
		}
	}
}
