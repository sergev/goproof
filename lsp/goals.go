package lsp

import (
	"encoding/json"
	"path/filepath"
	"time"

	"goproof/elab"
	"goproof/syntax"
)

// fileSnapshot is what the last check that elaborated a file found in
// it, by byte offsets in the text it checked: the worker makes it, and
// requests read it.
type fileSnapshot struct {
	text    string
	tactics []tacticSpan
}

// tacticSpan is a tactic and its goals (elab.TacticInfo).
type tacticSpan struct {
	from, to      int
	before, after []string
	failed        bool
}

// snapshot makes the snapshots of the files of a package from its info.
func snapshot(fset *syntax.FileSet, files []*syntax.SourceFile, info *elab.Info) map[string]*fileSnapshot {
	out := map[string]*fileSnapshot{}
	byFile := map[*syntax.File]*fileSnapshot{}
	for _, f := range files {
		file := fset.File(f.Pos())
		if file == nil || !filepath.IsAbs(f.Filename) {
			continue
		}
		fs := &fileSnapshot{text: string(file.Src())}
		out[f.Filename] = fs
		byFile[file] = fs
	}
	if info == nil {
		return out
	}
	for _, ti := range info.Tactics {
		file := fset.File(ti.From)
		fs := byFile[file]
		if fs == nil {
			continue
		}
		fs.tactics = append(fs.tactics, tacticSpan{file.Offset(ti.From), file.Offset(ti.To), ti.Before, ti.After, ti.Failed})
	}
	return out
}

// setSnapshots replaces the snapshots of files.
func (w *workspace) setSnapshots(snaps map[string]*fileSnapshot) {
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.snaps == nil {
		w.snaps = map[string]*fileSnapshot{}
	}
	for path, s := range snaps {
		w.snaps[path] = s
	}
}

// fileSnapshot returns the snapshot of a file, after waiting a while for
// the checks scheduled, so that it is of the latest text if it can be. It
// stops waiting early once ready reports that the snapshot will do.
func (w *workspace) fileSnapshot(path string, wait time.Duration, ready func(*fileSnapshot) bool) *fileSnapshot {
	deadline := time.Now().Add(wait)
	for {
		w.mu.Lock()
		busy, s := w.busy, w.snaps[path]
		w.mu.Unlock()
		if !busy || time.Now().After(deadline) || s != nil && ready != nil && ready(s) {
			return s
		}
		time.Sleep(2 * time.Millisecond)
	}
}

// mapOffset maps an offset in text to the text old that it was edited
// from, outside the part that changed; in it, to its start.
func mapOffset(text, old string, off int) int {
	if text == old {
		return off
	}
	pre := 0
	for pre < len(text) && pre < len(old) && text[pre] == old[pre] {
		pre++
	}
	if off <= pre {
		return off
	}
	suf := 0
	for suf < len(text)-pre && suf < len(old)-pre && text[len(text)-1-suf] == old[len(old)-1-suf] {
		suf++
	}
	if off >= len(text)-suf {
		return off - len(text) + len(old)
	}
	return pre
}

// goalsAt returns the tactic whose goals the position off shows: the
// innermost one that contains it, or else the last one before it in the
// innermost one that contains it. It returns nil outside proofs.
func (s *fileSnapshot) goalsAt(off int) *tacticSpan {
	var inner *tacticSpan
	for i := range s.tactics {
		t := &s.tactics[i]
		if t.from <= off && off <= t.to && (inner == nil || t.to-t.from < inner.to-inner.from) {
			inner = t
		}
	}
	if inner == nil {
		return nil
	}
	var prev *tacticSpan
	for i := range s.tactics {
		t := &s.tactics[i]
		if t != inner && t.to <= off && t.from >= inner.from && t.to <= inner.to && (prev == nil || t.to > prev.to || t.to == prev.to && t.from < prev.from) {
			prev = t
		}
	}
	// Inside a block, after one of its tactics: the state after it, unless
	// the position is in a tactic inside it.
	if prev != nil && inner.isBlock(s.tactics) {
		return prev
	}
	return inner
}

// isBlock reports whether t contains other tactics.
func (t *tacticSpan) isBlock(all []tacticSpan) bool {
	for i := range all {
		u := &all[i]
		if u != t && u.from >= t.from && u.to <= t.to && u.to-u.from < t.to-t.from {
			return true
		}
	}
	return false
}

// goalsResult is the result of goproof/goals.
type goalsResult struct {
	Before []string `json:"before"`
	After  []string `json:"after"`
	Failed bool     `json:"failed,omitempty"`
	Range  Range    `json:"range"`
}

// goals answers goproof/goals: the goals before and after the tactic at a
// position (doc/Editor.md §7.2).
func (s *Server) goals(params json.RawMessage) (any, error) {
	var p struct {
		TextDocument struct {
			URI string `json:"uri"`
		} `json:"textDocument"`
		Position Position `json:"position"`
	}
	if err := decode(params, &p); err != nil {
		return nil, err
	}
	d := s.document(p.TextDocument.URI)
	ws := s.workspace()
	if d == nil || ws == nil || d.Path == "" {
		return nil, nil
	}
	enc := s.positionEncoding()
	text := s.documentText(p.TextDocument.URI)
	cur := textDocument(text)
	pos := cur.Offset(p.Position, enc)
	// The goals of the current text, once its check has passed the
	// position, even if it goes on with the declarations after it.
	snap := ws.fileSnapshot(d.Path, 2*time.Second, func(s *fileSnapshot) bool {
		return s.text == text && s.goalsAt(pos) != nil
	})
	if snap == nil {
		return nil, nil
	}
	off := mapOffset(text, snap.text, pos)
	t := snap.goalsAt(off)
	if t == nil {
		return nil, nil
	}
	from, to := mapOffset(snap.text, text, t.from), mapOffset(snap.text, text, t.to)
	return goalsResult{
		Before: nonNil(t.before),
		After:  nonNil(t.after),
		Failed: t.failed,
		Range:  Range{cur.Position(from, enc), cur.Position(to, enc)},
	}, nil
}

func nonNil(s []string) []string {
	if s == nil {
		return []string{}
	}
	return s
}
