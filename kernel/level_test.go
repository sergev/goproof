package kernel

import "testing"

var (
	lu = LParam("u")
	lv = LParam("v")
	lw = LParam("w")
)

func TestLevelString(t *testing.T) {
	tests := []struct {
		l    *Level
		want string
	}{
		{LZero(), "0"},
		{LNum(3), "3"},
		{LSucc(lu), "u+1"},
		{LMax(lu, LSucc(lv)), "max(u, v+1)"},
		{LSucc(LSucc(LIMax(lu, lv))), "imax(u, v)+2"},
	}
	for _, tt := range tests {
		if got := tt.l.String(); got != tt.want {
			t.Errorf("String = %s, want %s", got, tt.want)
		}
	}
}

func TestLevelEquiv(t *testing.T) {
	tests := []struct {
		a, b  *Level
		equiv bool
	}{
		{lu, lu, true},
		{lu, lv, false},
		{LMax(lu, lv), LMax(lv, lu), true},
		{LMax(lu, LMax(lv, lw)), LMax(LMax(lu, lv), lw), true},
		{LMax(lu, lu), lu, true},
		{LMax(lu, LZero()), lu, true},
		{LMax(LNum(1), LNum(2)), LNum(2), true},
		{LMax(LSucc(lu), lu), LSucc(lu), true},
		{LMax(LNum(1), LSucc(lu)), LSucc(lu), true},
		{LMax(LNum(2), LSucc(lu)), LSucc(lu), false},
		{LSucc(LMax(lu, lv)), LMax(LSucc(lv), LSucc(lu)), true},
		{LIMax(lu, LZero()), LZero(), true},
		{LIMax(lu, LSucc(lv)), LMax(lu, LSucc(lv)), true},
		{LIMax(LZero(), lv), lv, true},
		{LIMax(lu, lu), lu, true},
		// imax that becomes max is normalized as a max.
		{LIMax(LSucc(lu), LNum(1)), LMax(LSucc(lu), LNum(1)), true},
		{LIMax(LSucc(lu), LNum(1)), LSucc(lu), true},
		{LSucc(LIMax(lv, LSucc(lu))), LMax(LSucc(LSucc(lu)), LSucc(lv)), true},
		// imax(u, v) is not max(u, v): it is 0 when v is 0.
		{LIMax(lu, lv), LMax(lu, lv), false},
		{LIMax(lu, lv), lv, false},
	}
	for _, tt := range tests {
		if got := levelEquiv(tt.a, tt.b); got != tt.equiv {
			t.Errorf("levelEquiv(%s, %s) = %v", tt.a, tt.b, got)
		}
		if got := levelEquiv(tt.b, tt.a); got != tt.equiv {
			t.Errorf("levelEquiv(%s, %s) = %v", tt.b, tt.a, got)
		}
	}
}

func TestLevelGeq(t *testing.T) {
	tests := []struct {
		a, b *Level
		geq  bool
	}{
		{lu, LZero(), true},
		{LSucc(lu), lu, true},
		{lu, LSucc(lu), false},
		{LMax(lu, lv), lu, true},
		{LMax(lu, lv), lv, true},
		{lu, LMax(lu, lv), false},
		{LSucc(LMax(lu, lv)), LMax(lu, lv), true},
		{LNum(3), LNum(2), true},
		{LNum(2), LNum(3), false},
		{LSucc(lu), LNum(1), true},
		{LSucc(lu), LNum(2), false},
		{LMax(lu, lv), LIMax(lu, lv), true},
		{LIMax(lu, lv), lv, true},
		{LIMax(lu, lv), lu, false},
		{lu, lv, false},
		{LSucc(lu), LSucc(lv), false},
	}
	for _, tt := range tests {
		if got := levelGeq(tt.a, tt.b); got != tt.geq {
			t.Errorf("levelGeq(%s, %s) = %v", tt.a, tt.b, got)
		}
	}
}

func TestLevelInstantiate(t *testing.T) {
	l := LIMax(lu, LSucc(lv))
	got := instantiateLevel(l, []string{"u", "v"}, []*Level{LNum(2), LZero()})
	if !levelEquiv(got, LNum(2)) {
		t.Errorf("instantiate = %s", got)
	}
	got = instantiateLevel(LIMax(lu, lv), []string{"v"}, []*Level{LZero()})
	if !levelEquiv(got, LZero()) {
		t.Errorf("imax(u, 0) = %s", got)
	}
}

func TestUndeclaredParam(t *testing.T) {
	l := LMax(lu, LSucc(lv))
	if _, ok := undeclaredParam(l, []string{"u", "v"}); ok {
		t.Error("all declared")
	}
	if n, ok := undeclaredParam(l, []string{"u"}); !ok || n != "v" {
		t.Errorf("undeclared = %q, %v", n, ok)
	}
}
