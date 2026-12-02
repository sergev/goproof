package lsp

import (
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"testing"
	"time"
)

// TestResponsiveness types into a proof of a file, a keystroke at a time,
// and asks for the goals at the cursor after each: the answer must come
// within the budget of doc/Editor.md, 200 ms, with a margin for CI.
func TestResponsiveness(t *testing.T) {
	if testing.Short() {
		t.Skip("slow")
	}
	files := []struct {
		name  string
		first bool // type into the first proof, not the last
	}{
		{"../std/order/order.gp", false},          // the size of std/prelude/nat_order.gp
		{"../examples/exercises/lists.gp", false}, // a package of six files
		{"../std/nat/dvd.gp", false},              // slow proofs
		{"../std/nat/dvd.gp", true},               // and after them
	}
	for _, f := range files {
		name := f.name
		t.Run(filepath.Base(filepath.Dir(name)), func(t *testing.T) {
			path, _ := filepath.Abs(name)
			src, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			text := string(src)
			c := newClient(t, Options{CacheDir: t.TempDir(), Log: respondLog(t)})
			c.initialize()
			uri := c.open(path, text)
			c.diagnostics(uri)
			// A comment line at the start of the last proof, to type into.
			bodies := regexp.MustCompile(`(?m)^theorem .*\{\n`).FindAllStringIndex(text, -1)
			at := bodies[len(bodies)-1][1]
			if f.first {
				at = bodies[0][1]
			}
			text = text[:at] + "\t// \n" + text[at:]
			at += len("\t// ")
			version := 2
			c.change(uri, version, text)
			c.diagnostics(uri)
			var times []time.Duration
			for _, ch := range "typing..." {
				text = text[:at] + string(ch) + text[at:]
				at++
				version++
				start := time.Now()
				c.change(uri, version, text)
				r := c.goalsAtOffset(uri, text, at)
				times = append(times, time.Since(start))
				if r == nil {
					t.Fatalf("no goals in the proof")
				}
			}
			slices.Sort(times)
			median, worst := times[len(times)/2], times[len(times)-1]
			t.Logf("%s (first proof %v): median %v, worst %v", name, f.first, median.Round(time.Millisecond), worst.Round(time.Millisecond))
			if median > 200*time.Millisecond*margin() {
				t.Errorf("median %v over the budget", median)
			}
			c.request("shutdown", nil)
			c.exit()
		})
	}
}

// margin is the factor of the time budgets for slow machines: 3 on CI.
func margin() time.Duration {
	if os.Getenv("CI") != "" {
		return 3
	}
	return 1
}

// respondLog returns the log of the server, in $GOPROOF_LSP_LOG if set.
func respondLog(t *testing.T) *os.File {
	name := os.Getenv("GOPROOF_LSP_LOG")
	if name == "" {
		return nil
	}
	f, err := os.OpenFile(name, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { f.Close() })
	return f
}

// TestResponsivenessEarlyChange changes the proof of the first theorem of
// a slow package, so that the declarations after it are checked again: the
// goals in it must come before that check is done.
func TestResponsivenessEarlyChange(t *testing.T) {
	if testing.Short() {
		t.Skip("slow")
	}
	path, _ := filepath.Abs("../std/nat/dvd.gp")
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	text := string(src)
	c := newClient(t, Options{CacheDir: t.TempDir(), Log: respondLog(t)})
	c.initialize()
	uri := c.open(path, text)
	c.diagnostics(uri)
	bodies := regexp.MustCompile(`(?m)^theorem .*\{\n`).FindAllStringIndex(text, -1)
	at := bodies[0][1]
	for i, tactic := range []string{"\tsorry\n", "\tsorry\n\tsorry\n"} {
		edited := text[:at] + tactic + text[at:]
		start := time.Now()
		c.change(uri, i+2, edited)
		r := c.goalsAtOffset(uri, edited, at+2)
		d := time.Since(start)
		t.Logf("goals after a change of the first proof: %v", d.Round(time.Millisecond))
		if r == nil {
			t.Fatal("no goals")
		}
		if d > 200*time.Millisecond*margin() {
			t.Errorf("goals after %v, over the budget", d)
		}
	}
	c.request("shutdown", nil)
	c.exit()
}
