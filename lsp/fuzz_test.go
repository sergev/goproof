package lsp

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"strings"
	"testing"
)

func frame(bodies ...string) string {
	var b strings.Builder
	for _, s := range bodies {
		fmt.Fprintf(&b, "Content-Length: %d\r\n\r\n%s", len(s), s)
	}
	return b.String()
}

// FuzzLSP runs the server on arbitrary input: it must not panic, in the
// reader or in a handler, and must write only well-formed messages.
func FuzzLSP(f *testing.F) {
	initialize := `{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}`
	open := `{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///a.gp","version":1,"text":"package a\né😀\n"}}}`
	change := `{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///a.gp","version":2},"contentChanges":[{"range":{"start":{"line":1,"character":1},"end":{"line":1,"character":2}},"text":"x"}]}}`
	shutdown := `{"jsonrpc":"2.0","id":2,"method":"shutdown"}`
	f.Add(frame(initialize, open, change, shutdown, `{"jsonrpc":"2.0","method":"exit"}`))
	f.Add(frame(initialize, `{"jsonrpc":"2.0","id":"x","method":"nope","params":[]}`))
	f.Add("Content-Length: 3\r\n\r\n{}}Content-Length: x\r\n\r\n")
	f.Add(frame(`{"id":null}`, `[]`, `{"jsonrpc":"2.0","id":1.5,"method":"initialize","params":null}`))
	f.Fuzz(func(t *testing.T, in string) {
		var out, logb bytes.Buffer
		NewServer(strings.NewReader(in), &out, Options{Log: &logb}).Run()
		if strings.Contains(logb.String(), "panic:") {
			t.Fatalf("a handler panicked:\n%s", logb.String())
		}
		r := bufio.NewReader(&out)
		for {
			body, err := readMessage(r)
			if err != nil {
				break
			}
			if !json.Valid(body) {
				t.Fatalf("invalid JSON written: %s", body)
			}
		}
	})
}
