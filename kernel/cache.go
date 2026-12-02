package kernel

// cache is a map in two generations, so that it stays bounded without
// losing what is in use: when the caches are full, the current generation
// becomes the old one, and a hit in the old one is copied back. Results
// are deterministic, so what is dropped is only computed again.
type cache[K comparable, V any] struct {
	cur, old map[K]V
}

func newCache[K comparable, V any]() cache[K, V] {
	return cache[K, V]{cur: map[K]V{}}
}

func (c *cache[K, V]) get(k K) (V, bool) {
	if v, ok := c.cur[k]; ok {
		return v, true
	}
	v, ok := c.old[k]
	if ok {
		c.cur[k] = v
	}
	return v, ok
}

func (c *cache[K, V]) put(k K, v V) { c.cur[k] = v }

func (c *cache[K, V]) len() int { return len(c.cur) }

// age starts a new generation.
func (c *cache[K, V]) age() {
	c.old, c.cur = c.cur, map[K]V{}
}
