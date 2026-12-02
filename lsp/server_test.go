package lsp

import (
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"strings"
	"testing"
	"time"
)

// client drives a server over pipes, as an editor would.
type client struct {
	t     *testing.T
	in    *io.PipeWriter // the server's input
	msgs  chan message   // what the server writes
	done  chan int       // its exit status
	next  int
	saved []message // messages read while waiting for a response
}

func newClient(t *testing.T, opts Options) *client {
	t.Helper()
	inR, inW := io.Pipe()
	outR, outW := io.Pipe()
	c := &client{t: t, in: inW, msgs: make(chan message, 100), done: make(chan int, 1)}
	go func() {
		c.done <- NewServer(inR, outW, opts).Run()
		outW.Close()
	}()
	go func() {
		r := bufio.NewReader(outR)
		for {
			body, err := readMessage(r)
			if err != nil {
				close(c.msgs)
				return
			}
			var m message
			if err := json.Unmarshal(body, &m); err != nil {
				t.Errorf("server wrote bad JSON: %s", body)
			}
			c.msgs <- m
		}
	}()
	t.Cleanup(func() { inW.Close() })
	return c
}

// raw writes bytes to the server.
func (c *client) raw(s string) {
	c.t.Helper()
	if _, err := io.WriteString(c.in, s); err != nil {
		c.t.Fatalf("write: %v", err)
	}
}

// body writes a message with the body s.
func (c *client) body(s string) {
	c.t.Helper()
	c.raw(fmt.Sprintf("Content-Length: %d\r\n\r\n%s", len(s), s))
}

func (c *client) send(v any) {
	c.t.Helper()
	body, err := json.Marshal(v)
	if err != nil {
		c.t.Fatal(err)
	}
	c.raw(fmt.Sprintf("Content-Length: %d\r\n\r\n%s", len(body), body))
}

func (c *client) notify(method string, params any) {
	c.t.Helper()
	c.send(map[string]any{"jsonrpc": "2.0", "method": method, "params": params})
}

// request sends a request and returns its response.
func (c *client) request(method string, params any) message {
	c.t.Helper()
	c.next++
	id := c.next
	c.send(map[string]any{"jsonrpc": "2.0", "id": id, "method": method, "params": params})
	return c.response(fmt.Sprint(id))
}

// response waits for the response with the id, keeping other messages.
func (c *client) response(id string) message {
	c.t.Helper()
	for {
		m := c.read()
		if m.Method == "" && string(m.ID) == id {
			return m
		}
		c.saved = append(c.saved, m)
	}
}

func (c *client) read() message {
	c.t.Helper()
	select {
	case m, ok := <-c.msgs:
		if !ok {
			c.t.Fatal("the server closed its output")
		}
		return m
	case <-time.After(10 * time.Second):
		c.t.Fatal("no message from the server")
	}
	panic("unreachable")
}

func (c *client) initialize(encodings ...string) message {
	c.t.Helper()
	caps := map[string]any{}
	if encodings != nil {
		caps["general"] = map[string]any{"positionEncodings": encodings}
	}
	m := c.request("initialize", map[string]any{"processId": nil, "rootUri": nil, "capabilities": caps})
	c.notify("initialized", map[string]any{})
	return m
}

// exit sends exit and returns the exit status.
func (c *client) exit() int {
	c.t.Helper()
	c.notify("exit", nil)
	select {
	case code := <-c.done:
		return code
	case <-time.After(10 * time.Second):
		c.t.Fatal("the server did not exit")
	}
	return -1
}

func errorCode(m message) int {
	if m.Error == nil {
		return 0
	}
	return m.Error.Code
}

func TestSession(t *testing.T) {
	c := newClient(t, Options{})
	m := c.initialize()
	var init struct {
		Capabilities struct {
			PositionEncoding string `json:"positionEncoding"`
			TextDocumentSync struct {
				OpenClose bool `json:"openClose"`
				Change    int  `json:"change"`
			} `json:"textDocumentSync"`
		} `json:"capabilities"`
		ServerInfo struct{ Name string } `json:"serverInfo"`
	}
	if err := json.Unmarshal(m.Result, &init); err != nil || m.Error != nil {
		t.Fatalf("initialize: %s %v", m.Result, m.Error)
	}
	caps := init.Capabilities
	if caps.PositionEncoding != encUTF16 || !caps.TextDocumentSync.OpenClose || caps.TextDocumentSync.Change != 1 || init.ServerInfo.Name != "goproof" {
		t.Errorf("initialize result: %s", m.Result)
	}
	uri := "file:///tmp/a.gp"
	c.notify("textDocument/didOpen", map[string]any{"textDocument": map[string]any{"uri": uri, "languageId": "goproof", "version": 1, "text": "package a\n"}})
	c.notify("textDocument/didChange", map[string]any{
		"textDocument":   map[string]any{"uri": uri, "version": 2},
		"contentChanges": []any{map[string]any{"text": "package b\n"}},
	})
	c.notify("textDocument/didChange", map[string]any{
		"textDocument": map[string]any{"uri": uri, "version": 3},
		"contentChanges": []any{map[string]any{
			"range": Range{Position{0, 8}, Position{0, 9}},
			"text":  "cd",
		}},
	})
	c.notify("textDocument/didSave", map[string]any{"textDocument": map[string]any{"uri": uri}})
	if m := c.request("shutdown", nil); m.Error != nil || string(m.Result) != "null" {
		t.Errorf("shutdown: %s %v", m.Result, m.Error)
	}
	if m := c.request("textDocument/hover", map[string]any{}); errorCode(m) != codeInvalidRequest {
		t.Errorf("request after shutdown: %v", m.Error)
	}
	if code := c.exit(); code != 0 {
		t.Errorf("exit status %d after shutdown", code)
	}
}

func TestDocumentStore(t *testing.T) {
	s := NewServer(strings.NewReader(""), io.Discard, Options{})
	uri := "file:///tmp/a.gp"
	call := func(method string, params any) {
		t.Helper()
		body, _ := json.Marshal(params)
		if _, err := handlers[method](s, body); err != nil {
			t.Fatalf("%s: %v", method, err)
		}
	}
	call("textDocument/didOpen", map[string]any{"textDocument": map[string]any{"uri": uri, "version": 1, "text": "package a\n"}})
	call("textDocument/didChange", map[string]any{
		"textDocument": map[string]any{"uri": uri, "version": 2},
		"contentChanges": []any{
			map[string]any{"range": Range{Position{0, 8}, Position{0, 9}}, "text": "bc"},
			map[string]any{"range": Range{Position{1, 0}, Position{1, 0}}, "text": "// 😀\n"},
		},
	})
	d := s.document(uri)
	if d == nil || d.Text != "package bc\n// 😀\n" || d.Version != 2 || d.Path != "/tmp/a.gp" {
		t.Fatalf("document after changes: %+v", d)
	}
	call("textDocument/didClose", map[string]any{"textDocument": map[string]any{"uri": uri}})
	if s.document(uri) != nil {
		t.Errorf("document still open after close")
	}
	body, _ := json.Marshal(map[string]any{"textDocument": map[string]any{"uri": uri, "version": 3}, "contentChanges": []any{}})
	if _, err := handlers["textDocument/didChange"](s, body); err == nil {
		t.Errorf("change of a closed document: no error")
	}
}

func TestUTF8Encoding(t *testing.T) {
	c := newClient(t, Options{})
	m := c.initialize(encUTF8, encUTF16)
	if !strings.Contains(string(m.Result), `"positionEncoding":"utf-8"`) {
		t.Errorf("initialize with utf-8 offered: %s", m.Result)
	}
	c.request("shutdown", nil)
	c.exit()
}

func TestBadMessages(t *testing.T) {
	c := newClient(t, Options{})
	// Before initialize.
	if m := c.request("shutdown", nil); errorCode(m) != codeServerNotInitialized {
		t.Errorf("request before initialize: %+v", m.Error)
	}
	c.initialize()
	if m := c.request("initialize", map[string]any{}); errorCode(m) != codeInvalidRequest {
		t.Errorf("second initialize: %+v", m.Error)
	}
	if m := c.request("textDocument/unknown", map[string]any{}); errorCode(m) != codeMethodNotFound {
		t.Errorf("unknown method: %+v", m.Error)
	}
	if m := c.request("textDocument/didOpen", "not an object"); errorCode(m) != codeInvalidParams {
		t.Errorf("bad params: %+v", m.Error)
	}
	// A body that is not JSON: a parse error with a null id.
	c.raw("Content-Length: 5\r\n\r\n{abc}")
	if m := c.response("null"); errorCode(m) != codeParseError {
		t.Errorf("bad JSON: %+v", m.Error)
	}
	// A bad id.
	c.body(`{"jsonrpc":"2.0","id":[1],"method":"x"}`)
	if m := c.response("null"); errorCode(m) != codeInvalidRequest {
		t.Errorf("bad id: %+v", m.Error)
	}
	// Headers without a length, with a bad length, and garbage: skipped.
	c.raw("Content-Type: x\r\n\r\n")
	c.raw("Content-Length: -3\r\n\r\n")
	c.raw("garbage\r\n\r\n")
	c.raw("Content-Length: 99999999999999999999\r\n\r\n")
	// A notification of an unknown method, and a response: ignored.
	c.notify("$/unknown", nil)
	c.body(`{"jsonrpc":"2.0","id":7,"result":null}`)
	// The server still answers.
	if m := c.request("shutdown", nil); m.Error != nil {
		t.Errorf("shutdown after bad input: %+v", m.Error)
	}
	if len(c.saved) > 0 {
		t.Errorf("unexpected messages: %+v", c.saved)
	}
	if code := c.exit(); code != 0 {
		t.Errorf("exit status %d", code)
	}
}

func TestExitWithoutShutdown(t *testing.T) {
	c := newClient(t, Options{})
	c.initialize()
	if code := c.exit(); code != 1 {
		t.Errorf("exit status %d without shutdown, want 1", code)
	}
}

func TestEndOfInput(t *testing.T) {
	var out strings.Builder
	in := "Content-Length: 2\r\n\r\n{}Content-Length: 10\r\n\r\n{"
	if code := NewServer(strings.NewReader(in), &out, Options{}).Run(); code != 1 {
		t.Errorf("exit status %d at a truncated message", code)
	}
}

func TestPanicInHandler(t *testing.T) {
	handlers["test/panic"] = func(*Server, json.RawMessage) (any, error) { panic("boom") }
	defer delete(handlers, "test/panic")
	c := newClient(t, Options{})
	c.initialize()
	if m := c.request("test/panic", nil); errorCode(m) != codeInternalError {
		t.Errorf("panic in a handler: %+v", m.Error)
	}
	c.request("shutdown", nil)
	c.exit()
}
