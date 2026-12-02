// Package lsp is the language server of Goproof (doc/Editor.md): the
// Language Server Protocol over a stream, the documents an editor has
// open, and the requests about them.
package lsp

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"strconv"
	"strings"
	"sync"
)

// maxMessage bounds the body of one message, and maxHeader a header line.
const (
	maxMessage = 64 << 20
	maxHeader  = 1 << 10
)

// JSON-RPC and LSP error codes.
const (
	codeParseError           = -32700
	codeInvalidRequest       = -32600
	codeMethodNotFound       = -32601
	codeInvalidParams        = -32602
	codeInternalError        = -32603
	codeServerNotInitialized = -32002
	codeRequestCancelled     = -32800
)

// message is a JSON-RPC message as read: a request has an id and a
// method, a notification only a method, a response an id and no method.
type message struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id,omitempty"`
	Method  string          `json:"method,omitempty"`
	Params  json.RawMessage `json:"params,omitempty"`
	Result  json.RawMessage `json:"result,omitempty"`
	Error   *rpcError       `json:"error,omitempty"`
}

// rpcError is the error of a response.
type rpcError struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

func (e *rpcError) Error() string { return e.Message }

func errorf(code int, format string, args ...any) *rpcError {
	return &rpcError{code, fmt.Sprintf(format, args...)}
}

// response is a response as written: result is null on success.
type response struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id"`
	Result  any             `json:"result"`
}

type errorResponse struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id"`
	Error   *rpcError       `json:"error"`
}

type notification struct {
	JSONRPC string `json:"jsonrpc"`
	Method  string `json:"method"`
	Params  any    `json:"params"`
}

// errFraming is a header that cannot be read: the reader skips to the
// next blank line.
var errFraming = errors.New("bad message header")

// readMessage reads the body of the next message: headers, a blank line,
// and Content-Length bytes. At a bad header it returns errFraming, having
// skipped the headers; at the end of the input, io.EOF.
func readMessage(r *bufio.Reader) ([]byte, error) {
	length, bad, seen := -1, false, false
	for {
		line, err := readLine(r)
		if err != nil {
			if err == io.EOF && seen {
				err = io.ErrUnexpectedEOF
			}
			return nil, err
		}
		if line == "" {
			if !seen {
				continue // blank lines between messages
			}
			break
		}
		seen = true
		name, value, ok := strings.Cut(line, ":")
		if !ok {
			bad = true
			continue
		}
		if strings.EqualFold(strings.TrimSpace(name), "Content-Length") {
			n, err := strconv.Atoi(strings.TrimSpace(value))
			if err != nil || n < 0 || n > maxMessage {
				bad = true
				continue
			}
			length = n
		}
	}
	if bad || length < 0 {
		return nil, errFraming
	}
	// Read as the bytes come, so that a large length in a short input
	// allocates nothing.
	body, err := io.ReadAll(io.LimitReader(r, int64(length)))
	if err == nil && len(body) < length {
		err = io.ErrUnexpectedEOF
	}
	return body, err
}

// readLine reads a header line without its CR LF. A line longer than
// maxHeader is cut, and the rest skipped.
func readLine(r *bufio.Reader) (string, error) {
	var b []byte
	for {
		part, more, err := r.ReadLine()
		if err != nil {
			if err == io.EOF && len(b) > 0 {
				return string(b), nil
			}
			return "", err
		}
		if len(b) < maxHeader {
			b = append(b, part[:min(len(part), maxHeader-len(b))]...)
		}
		if !more {
			return string(bytes.TrimRight(b, "\r")), nil
		}
	}
}

// writer writes framed messages, one at a time.
type writer struct {
	mu  sync.Mutex
	out io.Writer
	err error // the first write error; later writes are dropped
}

func (w *writer) write(v any) error {
	body, err := json.Marshal(v)
	if err != nil {
		return err
	}
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.err != nil {
		return w.err
	}
	if _, err := fmt.Fprintf(w.out, "Content-Length: %d\r\n\r\n%s", len(body), body); err != nil {
		w.err = err
	}
	return w.err
}
