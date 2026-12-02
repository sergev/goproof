# The Goproof Language Specification

Stub.

```go
func double(n Nat) Nat { n + n }
```

<!-- continue -->
```go
theorem DoubleTwo() double(2) == 4 { rfl }
```

<!-- errors -->
```go
func bad() Nat { true } // ERROR "type mismatch"
```

<!-- fragment -->
```go
exact h
```

```go
import "std/logic"

theorem T(a, b Prop, h a && b) b && a { exact logic.AndComm.mp(h) }
```
