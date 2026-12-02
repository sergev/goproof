package cache

import (
	"testing"

	"goproof/elab"
	"goproof/kernel"
	"goproof/syntax"
)

// FuzzDecode checks that decoding never panics, and that what decodes is
// checked by the kernel when replayed: it is added, or rejected, but never
// panics either.
func FuzzDecode(f *testing.F) {
	env := kernel.NewEnv()
	recs := checkStd(f, env, "eq")
	e := &Entry{Key: "k", Records: recs, View: elab.View{Name: "eq", Path: "std/eq"}}
	dir := f.TempDir()
	if err := Store(dir, "std/eq", e); err != nil {
		f.Fatal(err)
	}
	data, err := readFile(file(dir, "std/eq"))
	if err != nil {
		f.Fatal(err)
	}
	f.Add(data)
	if r, err := EncodeRecords(recs[:3]); err == nil {
		f.Add(r)
	}
	f.Fuzz(func(t *testing.T, data []byte) {
		e, err := decodeEntry(data)
		var recs []kernel.Record
		if err == nil {
			recs = e.Records
		} else if recs, err = DecodeRecords(data); err != nil {
			return
		}
		fresh := kernel.NewEnv()
		prelude, err := elab.LoadPrelude(syntax.NewFileSet(), fresh)
		if err != nil {
			t.Fatal(err)
		}
		start := len(fresh.Records())
		for _, r := range recs {
			if fresh.Replay(r) != nil {
				fresh.Truncate(start)
				return
			}
		}
		if e != nil {
			elab.Restore(e.View, prelude, nil)
		}
	})
}
