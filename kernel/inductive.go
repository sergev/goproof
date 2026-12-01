package kernel

// IndType describes one type of an inductive group (spec §8.4): its name,
// its type Π(params). Π(indices). Sort(ℓ), and its constructors.
type IndType struct {
	Name  Name
	Type  *Expr
	Ctors []Ctor
}

// Ctor describes a constructor: its name and its type
// Π(params). Π(fields). T(params, indices).
type Ctor struct {
	Name Name
	Type *Expr
}
