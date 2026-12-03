package export

import (
	"bytes"
	"errors"
	"testing"

	"goproof/kernel"
)

// FuzzExport reads arbitrary input: Read never panics, what it reads
// writes back to the same records, and replaying them never panics.
func FuzzExport(f *testing.F) {
	f.Add([]byte(small))
	f.Add([]byte(Header + "\ninitnat\n0 name \"std/prelude\" \"Nat\"\n1 const 0\n2 nat 7\n3 name \"p\" \"N\"\ndef 3 1 2\n"))
	f.Add([]byte(Header + "\n0 zero\n1 param \"u\"\n2 max 0 1\n3 imax 1 2\n4 succ 3\n5 sort 4\n6 str \"a b\"\n"))
	f.Add([]byte(Header + "\n0 name \"p\" \"S\"\n1 zero\n2 sort 1\n3 bvar 0\n4 proj 0 0 3\n5 let \"x\" 2 3 4\n"))
	// Tampered: a non-positive type, and an axiom declared twice.
	f.Add([]byte(Header + "\ninitnat\n0 name \"p\" \"T\"\n1 zero\n2 succ 1\n3 sort 2\n4 const 0\n" +
		"5 name \"std/prelude\" \"Nat\"\n6 const 5\n7 pi d \"x\" 4 6\n8 pi d \"f\" 7 4\n9 name \"p\" \"T\" \"Mk\"\n" +
		"inductive 0 1\ntype 0 3 1\nctor 9 8\n10 name \"p\" \"A\"\n11 sort 1\naxiom 10 11\naxiom 10 11\n"))
	f.Fuzz(func(t *testing.T, data []byte) {
		recs, err := Read(bytes.NewReader(data))
		if err != nil {
			return
		}
		var b bytes.Buffer
		if err := Write(&b, recs); err != nil {
			t.Fatal(err)
		}
		back, err := Read(&b)
		if err != nil {
			t.Fatalf("written export does not read: %v\n%s", err, b.String())
		}
		if len(back) != len(recs) {
			t.Fatalf("%d records, read back %d", len(recs), len(back))
		}
		for i := range recs {
			if !recordEqual(recs[i], back[i]) {
				t.Fatalf("record %d differs", i)
			}
		}
		// Bounded: the interrupt runs every 4096 steps.
		env := kernel.NewEnv()
		n := 0
		env.SetInterrupt(func() error {
			if n++; n > 50 {
				return errors.New("limit")
			}
			return nil
		})
		for _, r := range recs {
			if env.Replay(r) != nil {
				break
			}
		}
	})
}
