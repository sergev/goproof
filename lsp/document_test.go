package lsp

import (
	"runtime"
	"testing"
)

func TestPositions(t *testing.T) {
	// é is 2 bytes and 1 UTF-16 unit; 😀 is 4 bytes and 2 units.
	text := "ab\r\né😀x\nlast\rcr\n"
	d := newDocument("file:///a.gp", 1, text)
	tests := []struct {
		off  int
		u16  Position
		u8   Position
		back int // the offset that u16 maps back to
	}{
		{0, Position{0, 0}, Position{0, 0}, 0},
		{2, Position{0, 2}, Position{0, 2}, 2},
		{3, Position{0, 2}, Position{0, 2}, 2}, // inside CR LF
		{4, Position{1, 0}, Position{1, 0}, 4},
		{6, Position{1, 1}, Position{1, 2}, 6},
		{8, Position{1, 1}, Position{1, 4}, 6}, // inside 😀
		{10, Position{1, 3}, Position{1, 6}, 10},
		{11, Position{1, 4}, Position{1, 7}, 11},
		{12, Position{2, 0}, Position{2, 0}, 12},
		{17, Position{3, 0}, Position{3, 0}, 17}, // after a lone CR
		{20, Position{4, 0}, Position{4, 0}, 20},
		{99, Position{4, 0}, Position{4, 0}, 20},
	}
	for _, tt := range tests {
		if got := d.Position(tt.off, encUTF16); got != tt.u16 {
			t.Errorf("Position(%d, utf-16) = %v, want %v", tt.off, got, tt.u16)
		}
		if got := d.Position(tt.off, encUTF8); got != tt.u8 {
			t.Errorf("Position(%d, utf-8) = %v, want %v", tt.off, got, tt.u8)
		}
		if got := d.Offset(tt.u16, encUTF16); got != tt.back {
			t.Errorf("Offset(%v, utf-16) = %d, want %d", tt.u16, got, tt.back)
		}
	}
	offsets := []struct {
		p   Position
		enc string
		off int
	}{
		{Position{1, 2}, encUTF16, 6},   // between the halves of 😀: its start
		{Position{1, 99}, encUTF16, 11}, // past the end of the line
		{Position{1, 99}, encUTF8, 11},
		{Position{0, 99}, encUTF16, 2}, // before CR LF
		{Position{9, 0}, encUTF16, len(text)},
		{Position{-1, 0}, encUTF16, 0},
		{Position{1, -1}, encUTF8, 4},
	}
	for _, tt := range offsets {
		if got := d.Offset(tt.p, tt.enc); got != tt.off {
			t.Errorf("Offset(%v, %s) = %d, want %d", tt.p, tt.enc, got, tt.off)
		}
	}
}

func TestURIs(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("Unix paths")
	}
	for _, tt := range []struct{ uri, path string }{
		{"file:///home/u/a.gp", "/home/u/a.gp"},
		{"file:///home/u/my%20proofs/a.gp", "/home/u/my proofs/a.gp"},
		{"untitled:Untitled-1", ""},
		{"::", ""},
	} {
		if got := uriPath(tt.uri); got != tt.path {
			t.Errorf("uriPath(%q) = %q, want %q", tt.uri, got, tt.path)
		}
	}
	if got := pathURI("/home/u/my proofs/a.gp"); got != "file:///home/u/my%20proofs/a.gp" {
		t.Errorf("pathURI = %q", got)
	}
}
