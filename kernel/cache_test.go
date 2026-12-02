package kernel

import "testing"

func TestCacheGenerations(t *testing.T) {
	c := newCache[int, string]()
	c.put(1, "a")
	c.age()
	c.put(2, "b")
	if v, ok := c.get(1); !ok || v != "a" {
		t.Fatalf("old entry lost: %q %v", v, ok)
	}
	c.age() // 1 was promoted, 2 is in the old generation
	if _, ok := c.get(1); !ok {
		t.Fatal("promoted entry lost")
	}
	if _, ok := c.get(2); !ok {
		t.Fatal("entry of the last generation lost")
	}
	c.age()
	c.age()
	if _, ok := c.get(2); ok {
		t.Fatal("unused entry kept for two generations")
	}
}
