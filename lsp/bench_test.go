package lsp

import (
	"io"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"goproof/limit"
)

// BenchmarkEdit measures a check after an edit, from the check before:
// a comment added to the last theorem, to a theorem in the middle, and to
// the first function, which others use. Each iteration alternates between
// the edited and the original text.
func BenchmarkEdit(b *testing.B) {
	for _, name := range []string{"../std/order/order.gp", "../std/nat/dvd.gp", "../examples/exercises/lists.gp"} {
		path, _ := filepath.Abs(name)
		src, err := os.ReadFile(path)
		if err != nil {
			b.Fatal(err)
		}
		text := string(src)
		bodies := regexp.MustCompile(`(?m)^(theorem|func) .*\{\n`).FindAllStringIndex(text, -1)
		var funcAt int = -1
		for _, s := range bodies {
			if strings.HasPrefix(text[s[0]:], "func ") {
				funcAt = s[1]
				break
			}
		}
		cases := []struct {
			name string
			at   int
		}{
			{"last", bodies[len(bodies)-1][1]},
			{"middle", bodies[len(bodies)/2][1]},
			{"func", funcAt},
		}
		for _, c := range cases {
			if c.at < 0 {
				continue
			}
			b.Run(filepath.Base(filepath.Dir(name))+"/"+c.name, func(b *testing.B) {
				s := NewServer(strings.NewReader(""), io.Discard, Options{})
				w := makeWorkspace(s)
				guard := limit.New(0)
				edited := text[:c.at] + "\t// edited\n" + text[c.at:]
				w.check(path, map[string][]byte{path: src}, guard)
				b.ResetTimer()
				for i := range b.N {
					v := edited
					if i%2 == 1 {
						v = text
					}
					w.check(path, map[string][]byte{path: []byte(v)}, guard)
				}
			})
		}
	}
}
