// Package option defines optional values, and proves facts about them.
package option

var (
	[u, v, w Level]
	[A Type(u)]
	[B Type(v)]
	[C Type(w)]
)

// An optional value: None, or Some(a).
type Option inductive {
	None
	Some(val A)
}

// f applied to the value, if there is one.
func (o Option[A]) Map(f func(a A) B) Option[B] {
	switch o {
	case None:    None
	case Some(a): Some(f(a))
	}
}

// f applied to the value, if there is one, with f's result.
func (o Option[A]) Bind(f func(a A) Option[B]) Option[B] {
	switch o {
	case None:    None
	case Some(a): f(a)
	}
}

// The value, or d if there is none.
func (o Option[A]) GetD(d A) A {
	switch o {
	case None:    d
	case Some(a): a
	}
}

// Whether there is a value.
func (o Option[A]) IsSome() Bool {
	switch o {
	case None:    false
	case Some(_): true
	}
}

// Whether there is none.
func (o Option[A]) IsNone() Bool { not(o.IsSome()) }

// The value, given a proof that there is one.
func (o Option[A]) Get(h o.IsSome() == true) A {
	switch o {
	case None:    Bool.NoConfusion(h)
	case Some(a): a
	}
}

// Constructors.
theorem SomeInj[a, b A](h Option.Some(a) == Option.Some(b)) a == b {
	injection h as e
	exact e
}

@simp
theorem SomeIff(a, b A) Option.Some(a) == Option.Some(b) <-> a == b {
	constructor
	intro h; exact SomeInj(h)
	intro h; rewrite h
}

@simp
theorem SomeNeNone(a A) Option.Some(a) != Option.None {
	intro h
	injection h
}

@simp
theorem NoneNeSome(a A) Option.None != Option.Some(a) {
	intro h
	injection h
}

// Decidable equality, when the values have it.
func DecEqOption[d DecidableEq[A]](o, p Option[A]) Decidable[o == p] {
	switch o, p {
	case None, None:       Decidable.IsTrue(Eq.Refl)
	case None, Some(b):    Decidable.IsFalse(NoneNeSome(b))
	case Some(a), None:    Decidable.IsFalse(SomeNeNone(a))
	case Some(a), Some(b): DecOfIff[d: DecidableEq.decEq(a, b)](SomeIff(a, b))
	}
}

instance OptionDecidableEq[d DecidableEq[A]] DecidableEq[Option[A]] {decEq: DecEqOption}

// Map.
@simp
theorem MapNone(f func(a A) B) Option.None.Map(f) == Option.None { rfl }

@simp
theorem MapSome(a A, f func(a A) B) Option.Some(a).Map(f) == Option.Some(f(a)) { rfl }

@simp
theorem (o Option[A]) MapId() o.Map(func(a A) { a }) == o {
	cases o {
	case None:    rfl
	case Some(a): rfl
	}
}

@simp
theorem (o Option[A]) MapMap(f func(a A) B, g func(b B) C) o.Map(f).Map(g) == o.Map(func(a A) { g(f(a)) }) {
	cases o {
	case None:    rfl
	case Some(a): rfl
	}
}

theorem (o Option[A]) MapEqNone(f func(a A) B) o.Map(f) == Option.None <-> o == Option.None {
	cases o {
	case None:    simp
	case Some(a): simp
	}
}

// Bind.
@simp
theorem BindNone(f func(a A) Option[B]) Option.None.Bind(f) == Option.None { rfl }

@simp
theorem BindSome(a A, f func(a A) Option[B]) Option.Some(a).Bind(f) == f(a) { rfl }

@simp
theorem (o Option[A]) BindSomeRight() o.Bind(Option.Some) == o {
	cases o {
	case None:    rfl
	case Some(a): rfl
	}
}

theorem (o Option[A]) BindAssoc(f func(a A) Option[B], g func(b B) Option[C]) o.Bind(f).Bind(g) == o.Bind(func(a A) { f(a).Bind(g) }) {
	cases o {
	case None:    rfl
	case Some(a): rfl
	}
}

theorem (o Option[A]) MapEqBind(f func(a A) B) o.Map(f) == o.Bind(func(a A) { Option.Some(f(a)) }) {
	cases o {
	case None:    rfl
	case Some(a): rfl
	}
}

// GetD.
@simp
theorem GetDNone(d A) Option.None.GetD(d) == d { rfl }

@simp
theorem GetDSome(a, d A) Option.Some(a).GetD(d) == a { rfl }

@simp
theorem (o Option[A]) GetDMap(f func(a A) B, d A) o.Map(f).GetD(f(d)) == f(o.GetD(d)) {
	cases o {
	case None:    rfl
	case Some(a): rfl
	}
}

// IsSome and Get.
@simp
theorem IsSomeNone() Option.None[A: A].IsSome() == false { rfl }

@simp
theorem IsSomeSome(a A) Option.Some(a).IsSome() == true { rfl }

@simp
theorem (o Option[A]) IsSomeMap(f func(a A) B) o.Map(f).IsSome() == o.IsSome() {
	cases o {
	case None:    rfl
	case Some(a): rfl
	}
}

theorem (o Option[A]) IsSomeIff() o.IsSome() == true <-> exists(a A) o == Option.Some(a) {
	cases o {
	case None:
		constructor
		intro h; injection h
		intro {a, h}; injection h
	case Some(a):
		constructor
		intro _; exact Exists.Intro(a, Eq.Refl)
		intro _; rfl
	}
}

@simp
theorem GetSome(a A, h Option.Some(a).IsSome() == true) Option.Some(a).Get(h) == a { rfl }

theorem (o Option[A]) SomeGet(h o.IsSome() == true) Option.Some(o.Get(h)) == o {
	cases o {
	case None:    injection h
	case Some(a): rfl
	}
}

// Extensionality: options with the same value are equal.
theorem (o Option[A]) Ext(p Option[A], h forall(a A) o == Option.Some(a) <-> p == Option.Some(a)) o == p {
	cases o {
	case None:
		cases p {
		case None:    rfl
		case Some(b): exfalso; exact NoneNeSome(b, h(b).mpr(Eq.Refl))
		}
	case Some(a):
		exact (h(a).mp(Eq.Refl)).Symm()
	}
}
