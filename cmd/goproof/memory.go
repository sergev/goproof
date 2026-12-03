package main

import "goproof/limit"

// defaultMaxMem is the memory limit without -maxmem or GOMEMLIMIT.
const defaultMaxMem = limit.DefaultMaxMem

// memSize is a size in bytes, given as a number with an optional suffix
// KiB, MiB, or GiB.
type memSize = limit.Size

// defaultLimit is GOMEMLIMIT if set, else defaultMaxMem.
func defaultLimit() memSize { return limit.DefaultSize() }
