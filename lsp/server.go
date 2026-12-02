package lsp

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log"
	"path/filepath"
	"slices"
	"sync"
	"time"
)

// Options configure a server.
type Options struct {
	MaxMem   int64         // the memory limit of a check, in bytes; 0 for none
	Timeout  time.Duration // the time limit of a declaration; 0 for none
	Log      io.Writer     // a log of messages and checks, or nil
	Version  string        // the server's version, for initialize
	CacheDir string        // the .gpo cache, or "" for none
}

// Server states.
const (
	stateNew = iota
	stateRunning
	stateShutdown
)

// Server is a language server on one stream.
type Server struct {
	opts Options
	in   *bufio.Reader
	out  *writer
	log  *log.Logger

	mu       sync.Mutex // guards what follows
	state    int
	encoding string               // the position encoding agreed on
	docs     map[string]*Document // by URI
	ws       *workspace           // from initialize on
}

// handler answers a request, or handles a notification (its result is
// then dropped). Params are the raw params of the message.
type handler func(s *Server, params json.RawMessage) (any, error)

// handlers are the methods the server implements.
var handlers map[string]handler

// async are the requests answered in a goroutine of their own: they may
// wait for a check, which must not stop the reading of changes.
var async = map[string]bool{"goproof/goals": true, "textDocument/hover": true, "textDocument/definition": true, "textDocument/completion": true}

func init() {
	handlers = map[string]handler{
		"initialize":                      (*Server).initialize,
		"initialized":                     func(*Server, json.RawMessage) (any, error) { return nil, nil },
		"shutdown":                        (*Server).shutdown,
		"$/cancelRequest":                 func(*Server, json.RawMessage) (any, error) { return nil, nil },
		"$/setTrace":                      func(*Server, json.RawMessage) (any, error) { return nil, nil },
		"textDocument/didOpen":            (*Server).didOpen,
		"textDocument/didChange":          (*Server).didChange,
		"textDocument/didClose":           (*Server).didClose,
		"textDocument/didSave":            (*Server).didSave,
		"workspace/didChangeWatchedFiles": (*Server).didChangeWatchedFiles,
		"goproof/goals":                   (*Server).goals,
		"textDocument/hover":              (*Server).hover,
		"textDocument/definition":         (*Server).definition,
		"textDocument/completion":         (*Server).completion,
		"textDocument/formatting":         (*Server).formatting,
	}
}

// NewServer returns a server that reads from in and writes to out.
func NewServer(in io.Reader, out io.Writer, opts Options) *Server {
	logw := opts.Log
	if logw == nil {
		logw = io.Discard
	}
	return &Server{
		opts:     opts,
		in:       bufio.NewReader(in),
		out:      &writer{out: out},
		log:      log.New(logw, "", log.Ltime|log.Lmicroseconds),
		encoding: encUTF16,
		docs:     map[string]*Document{},
	}
}

// Run serves until exit or the end of the input, and returns the exit
// status: 0 after shutdown, 1 otherwise, as LSP says.
func (s *Server) Run() int {
	for {
		body, err := readMessage(s.in)
		if errors.Is(err, errFraming) {
			s.log.Printf("dropped a message: %v", err)
			continue
		}
		if err != nil {
			if err != io.EOF {
				s.log.Printf("reading: %v", err)
			}
			return s.exitCode()
		}
		if exit := s.handle(body); exit {
			return s.exitCode()
		}
	}
}

func (s *Server) exitCode() int {
	s.mu.Lock()
	ws := s.ws
	s.ws = nil
	s.mu.Unlock()
	if ws != nil {
		ws.stop()
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.state == stateShutdown {
		return 0
	}
	return 1
}

// handle handles one message, and reports whether it is exit.
func (s *Server) handle(body []byte) (exit bool) {
	var m message
	if err := json.Unmarshal(body, &m); err != nil {
		s.log.Printf("bad message: %v", err)
		s.replyError(json.RawMessage("null"), errorf(codeParseError, "parse error: %v", err))
		return false
	}
	isRequest := len(m.ID) > 0 && string(m.ID) != "null"
	if !validID(m.ID) {
		s.replyError(json.RawMessage("null"), errorf(codeInvalidRequest, "invalid id %s", m.ID))
		return false
	}
	if m.Method == "" {
		if !isRequest {
			s.replyError(json.RawMessage("null"), errorf(codeInvalidRequest, "a message needs a method or an id"))
		}
		return false // a response to a request of ours: none are sent
	}
	s.log.Printf("<- %s %s", m.Method, m.ID)
	if m.Method == "exit" {
		return true
	}
	s.mu.Lock()
	state := s.state
	s.mu.Unlock()
	h := handlers[m.Method]
	switch {
	case state == stateNew && m.Method != "initialize":
		if isRequest {
			s.replyError(m.ID, errorf(codeServerNotInitialized, "the server is not initialized"))
		}
		return false
	case state != stateNew && m.Method == "initialize":
		if isRequest {
			s.replyError(m.ID, errorf(codeInvalidRequest, "the server is initialized already"))
		}
		return false
	case state == stateShutdown:
		if isRequest {
			s.replyError(m.ID, errorf(codeInvalidRequest, "the server is shut down"))
		}
		return false
	case h == nil:
		if isRequest {
			s.replyError(m.ID, errorf(codeMethodNotFound, "method not found: %s", m.Method))
		}
		return false
	}
	if async[m.Method] && isRequest {
		go s.answer(m, h)
		return false
	}
	s.answer(m, h)
	return false
}

// answer runs the handler of a message, and replies if it is a request.
func (s *Server) answer(m message, h handler) {
	isRequest := len(m.ID) > 0 && string(m.ID) != "null"
	result, err := s.call(h, m.Params)
	if !isRequest {
		if err != nil {
			s.log.Printf("%s: %v", m.Method, err)
		}
		return
	}
	if err != nil {
		var re *rpcError
		if !errors.As(err, &re) {
			re = errorf(codeInternalError, "%v", err)
		}
		s.replyError(m.ID, re)
		return
	}
	s.reply(m.ID, result)
}

// call runs a handler, turning a panic into an internal error: a bug in
// one request must not stop the server.
func (s *Server) call(h handler, params json.RawMessage) (result any, err error) {
	defer func() {
		if r := recover(); r != nil {
			s.log.Printf("panic: %v", r)
			result, err = nil, errorf(codeInternalError, "internal error: %v", r)
		}
	}()
	return h(s, params)
}

// validID reports whether id is absent, null, a number, or a string.
func validID(id json.RawMessage) bool {
	if len(id) == 0 {
		return true
	}
	var v any
	if json.Unmarshal(id, &v) != nil {
		return false
	}
	switch v.(type) {
	case nil, float64, string:
		return true
	}
	return false
}

func (s *Server) reply(id json.RawMessage, result any) {
	s.send(response{JSONRPC: "2.0", ID: id, Result: result})
}

func (s *Server) replyError(id json.RawMessage, e *rpcError) {
	s.log.Printf("-> error %s: %s", id, e.Message)
	s.send(errorResponse{JSONRPC: "2.0", ID: id, Error: e})
}

func (s *Server) notify(method string, params any) {
	s.send(notification{JSONRPC: "2.0", Method: method, Params: params})
}

func (s *Server) send(v any) {
	if err := s.out.write(v); err != nil {
		s.log.Printf("writing: %v", err)
	}
}

// decode decodes params into v, as an invalid-params error.
func decode(params json.RawMessage, v any) error {
	if len(params) == 0 {
		return errorf(codeInvalidParams, "missing params")
	}
	if err := json.Unmarshal(params, v); err != nil {
		return errorf(codeInvalidParams, "invalid params: %v", err)
	}
	return nil
}

type initializeParams struct {
	Capabilities struct {
		General struct {
			PositionEncodings []string `json:"positionEncodings"`
		} `json:"general"`
	} `json:"capabilities"`
}

func (s *Server) initialize(params json.RawMessage) (any, error) {
	var p initializeParams
	if err := decode(params, &p); err != nil {
		return nil, err
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if slices.Contains(p.Capabilities.General.PositionEncodings, encUTF8) {
		s.encoding = encUTF8
	}
	s.state = stateRunning
	s.ws = newWorkspace(s)
	return map[string]any{
		"capabilities": map[string]any{
			"positionEncoding":           s.encoding,
			"hoverProvider":              true,
			"definitionProvider":         true,
			"documentFormattingProvider": true,
			"completionProvider":         map[string]any{"triggerCharacters": []string{"."}},
			"textDocumentSync": map[string]any{
				"openClose": true,
				"change":    1, // full
				"save":      map[string]any{"includeText": false},
			},
		},
		"serverInfo": map[string]any{"name": "goproof", "version": s.opts.Version},
	}, nil
}

func (s *Server) shutdown(json.RawMessage) (any, error) {
	s.mu.Lock()
	s.state = stateShutdown
	ws := s.ws
	s.ws = nil
	s.mu.Unlock()
	if ws != nil {
		ws.stop()
	}
	return nil, nil
}

// schedule asks the workspace to check the packages of the paths.
func (s *Server) schedule(paths ...string) {
	s.mu.Lock()
	ws := s.ws
	s.mu.Unlock()
	if ws != nil {
		ws.schedule(paths...)
	}
}

// openDocuments returns copies of the open documents.
func (s *Server) openDocuments() []Document {
	s.mu.Lock()
	defer s.mu.Unlock()
	var docs []Document
	for _, d := range s.docs {
		docs = append(docs, Document{URI: d.URI, Path: d.Path, Version: d.Version, Text: d.Text})
	}
	return docs
}

// positionEncoding returns the position encoding agreed on.
func (s *Server) positionEncoding() string {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.encoding
}

type textDocumentItem struct {
	URI     string `json:"uri"`
	Version int    `json:"version"`
	Text    string `json:"text"`
}

type versionedTextDocument struct {
	URI     string `json:"uri"`
	Version int    `json:"version"`
}

type contentChange struct {
	Range *Range `json:"range"`
	Text  string `json:"text"`
}

func (s *Server) didOpen(params json.RawMessage) (any, error) {
	var p struct {
		TextDocument textDocumentItem `json:"textDocument"`
	}
	if err := decode(params, &p); err != nil {
		return nil, err
	}
	td := p.TextDocument
	d := newDocument(td.URI, td.Version, td.Text)
	s.mu.Lock()
	s.docs[td.URI] = d
	s.mu.Unlock()
	s.schedule(d.Path)
	return nil, nil
}

func (s *Server) didChange(params json.RawMessage) (any, error) {
	var p struct {
		TextDocument   versionedTextDocument `json:"textDocument"`
		ContentChanges []contentChange       `json:"contentChanges"`
	}
	if err := decode(params, &p); err != nil {
		return nil, err
	}
	s.mu.Lock()
	d := s.docs[p.TextDocument.URI]
	if d == nil {
		s.mu.Unlock()
		return nil, fmt.Errorf("change of a document that is not open: %s", p.TextDocument.URI)
	}
	for _, c := range p.ContentChanges {
		d.apply(c.Range, c.Text, s.encoding)
	}
	d.Version = p.TextDocument.Version
	path := d.Path
	s.mu.Unlock()
	s.schedule(path)
	return nil, nil
}

func (s *Server) didClose(params json.RawMessage) (any, error) {
	var p struct {
		TextDocument versionedTextDocument `json:"textDocument"`
	}
	if err := decode(params, &p); err != nil {
		return nil, err
	}
	s.mu.Lock()
	delete(s.docs, p.TextDocument.URI)
	s.mu.Unlock()
	// The package now reads the file on disk.
	s.schedule(uriPath(p.TextDocument.URI))
	return nil, nil
}

func (s *Server) didSave(params json.RawMessage) (any, error) {
	var p struct {
		TextDocument versionedTextDocument `json:"textDocument"`
	}
	if err := decode(params, &p); err != nil {
		return nil, err
	}
	s.schedule(uriPath(p.TextDocument.URI))
	return nil, nil
}

// didChangeWatchedFiles checks again the packages of .gp files that
// changed on disk.
func (s *Server) didChangeWatchedFiles(params json.RawMessage) (any, error) {
	var p struct {
		Changes []struct {
			URI string `json:"uri"`
		} `json:"changes"`
	}
	if err := decode(params, &p); err != nil {
		return nil, err
	}
	var paths []string
	for _, c := range p.Changes {
		if path := uriPath(c.URI); filepath.Ext(path) == ".gp" {
			paths = append(paths, path)
		}
	}
	s.schedule(paths...)
	return nil, nil
}

// workspace returns the workspace, or nil before initialize and after
// shutdown.
func (s *Server) workspace() *workspace {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.ws
}

// documentText returns the text of an open document.
func (s *Server) documentText(uri string) string {
	s.mu.Lock()
	defer s.mu.Unlock()
	if d := s.docs[uri]; d != nil {
		return d.Text
	}
	return ""
}

// document returns the open document of uri, or nil.
func (s *Server) document(uri string) *Document {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.docs[uri]
}
