package kernel

import "testing"

// Hand-built proofs of theorems from examples/: the kernel checks proof
// terms of the shape the elaborator will produce.

// theoremEnv has the built-in Nat and Bool, the other prelude types, and
// the equality lemmas CongrArg, Symm, and Trans at Type.
func theoremEnv(t testing.TB) *Env {
	t.Helper()
	env := NewEnv()
	must(t, env.InitNat())
	for _, d := range preludeInductives() {
		if n := d.types[0].Name; n == natName || n == boolName {
			continue
		}
		must(t, env.AddInductive(d.lparams, d.nparams, d.types))
	}
	one := LNum(1)
	eqT := func(a, x, y *Expr) *Expr { return eq(a, x, y, one) }
	// Eq.Rec at Type, eliminating into Prop.
	eqRec := func(a, x, motive, minor, y, h *Expr) *Expr {
		return app(cn("Eq.Rec", LZero(), one), a, x, motive, minor, y, h)
	}
	impl := func(name string, ty *Expr, body func(*Expr) *Expr) *Expr { return ilam(name, ty, body) }
	ipiT := func(name string, ty *Expr, body func(*Expr) *Expr) *Expr { return ipi(name, ty, body) }

	// CongrArg {A B} {a b : A} (f : A → B) (h : a == b) : f a == f b
	must(t, env.AddTheorem(nm("CongrArg"), nil,
		ipiT("A", typ, func(a *Expr) *Expr {
			return ipiT("B", typ, func(b *Expr) *Expr {
				return ipiT("x", a, func(x *Expr) *Expr {
					return ipiT("y", a, func(y *Expr) *Expr {
						return pi("f", arrow(a, b), func(f *Expr) *Expr {
							return arrow(eqT(a, x, y), eqT(b, app(f, x), app(f, y)))
						})
					})
				})
			})
		}),
		impl("A", typ, func(a *Expr) *Expr {
			return impl("B", typ, func(b *Expr) *Expr {
				return impl("x", a, func(x *Expr) *Expr {
					return impl("y", a, func(y *Expr) *Expr {
						return lam("f", arrow(a, b), func(f *Expr) *Expr {
							return lam("h", eqT(a, x, y), func(h *Expr) *Expr {
								motive := lam("z", a, func(z *Expr) *Expr {
									return lam("_", eqT(a, x, z), func(*Expr) *Expr {
										return eqT(b, app(f, x), app(f, z))
									})
								})
								return eqRec(a, x, motive, app(cn("Eq.Refl", one), b, app(f, x)), y, h)
							})
						})
					})
				})
			})
		})))

	// Symm {A} {a b : A} (h : a == b) : b == a
	must(t, env.AddTheorem(nm("Symm"), nil,
		ipiT("A", typ, func(a *Expr) *Expr {
			return ipiT("x", a, func(x *Expr) *Expr {
				return ipiT("y", a, func(y *Expr) *Expr { return arrow(eqT(a, x, y), eqT(a, y, x)) })
			})
		}),
		impl("A", typ, func(a *Expr) *Expr {
			return impl("x", a, func(x *Expr) *Expr {
				return impl("y", a, func(y *Expr) *Expr {
					return lam("h", eqT(a, x, y), func(h *Expr) *Expr {
						motive := lam("z", a, func(z *Expr) *Expr {
							return lam("_", eqT(a, x, z), func(*Expr) *Expr { return eqT(a, z, x) })
						})
						return eqRec(a, x, motive, app(cn("Eq.Refl", one), a, x), y, h)
					})
				})
			})
		})))

	// Trans {A} {a b c : A} (h1 : a == b) (h2 : b == c) : a == c
	must(t, env.AddTheorem(nm("Trans"), nil,
		ipiT("A", typ, func(a *Expr) *Expr {
			return ipiT("x", a, func(x *Expr) *Expr {
				return ipiT("y", a, func(y *Expr) *Expr {
					return ipiT("z", a, func(z *Expr) *Expr {
						return arrow(eqT(a, x, y), arrow(eqT(a, y, z), eqT(a, x, z)))
					})
				})
			})
		}),
		impl("A", typ, func(a *Expr) *Expr {
			return impl("x", a, func(x *Expr) *Expr {
				return impl("y", a, func(y *Expr) *Expr {
					return impl("z", a, func(z *Expr) *Expr {
						return lam("h1", eqT(a, x, y), func(h1 *Expr) *Expr {
							return lam("h2", eqT(a, y, z), func(h2 *Expr) *Expr {
								motive := lam("w", a, func(w *Expr) *Expr {
									return lam("_", eqT(a, y, w), func(*Expr) *Expr { return eqT(a, x, w) })
								})
								return eqRec(a, y, motive, h1, z, h2)
							})
						})
					})
				})
			})
		})))
	return env
}

func eq1(a, x, y *Expr) *Expr { return eq(a, x, y, LNum(1)) }

func congrArg(a, b, x, y, f, h *Expr) *Expr { return app(cn("CongrArg"), a, b, x, y, f, h) }
func symm(a, x, y, h *Expr) *Expr           { return app(cn("Symm"), a, x, y, h) }
func trans(a, x, y, z, h1, h2 *Expr) *Expr  { return app(cn("Trans"), a, x, y, z, h1, h2) }

// natInd builds Nat.Rec into Prop: induction on n with the given motive.
func natInd(motive func(n *Expr) *Expr, base *Expr, step func(k, ih *Expr) *Expr, n *Expr) *Expr {
	return app(Const(natName.Append("Rec"), LZero()),
		lam("n", nat, motive), base,
		lam("k", nat, func(k *Expr) *Expr {
			return lam("ih", motive(k), func(ih *Expr) *Expr { return step(k, ih) })
		}),
		n)
}

// TestAddComm proves commutativity of addition (examples/nat.gp).
func TestAddComm(t *testing.T) {
	env := theoremEnv(t)
	addCommProofs(t, env)
	add := func(m, n *Expr) *Expr { return app(Const(natName.Append("Add")), m, n) }
	refl := func(x *Expr) *Expr { return app(cn("Eq.Refl", LNum(1)), nat, x) }
	// A false statement is rejected: add(m, n) == m is not provable this way.
	mustFail(t, env.AddTheorem(nm("Bad"), nil,
		pi("m", nat, func(m *Expr) *Expr { return pi("n", nat, func(n *Expr) *Expr { return eq1(nat, add(m, n), m) }) }),
		lam("m", nat, func(m *Expr) *Expr {
			return lam("n", nat, func(*Expr) *Expr { return refl(m) })
		})), "wrong type")
}

// addCommProofs adds ZeroAdd, SuccAdd, and AddComm to env.
func addCommProofs(t testing.TB, env *Env) {
	add := func(m, n *Expr) *Expr { return app(Const(natName.Append("Add")), m, n) }
	refl := func(x *Expr) *Expr { return app(cn("Eq.Refl", LNum(1)), nat, x) }

	zeroAdd := func(n *Expr) *Expr { return eq1(nat, add(zero, n), n) }
	must(t, env.AddTheorem(nm("ZeroAdd"), nil, pi("n", nat, zeroAdd),
		lam("n", nat, func(n *Expr) *Expr {
			return natInd(zeroAdd, refl(zero), func(k, ih *Expr) *Expr {
				return congrArg(nat, nat, add(zero, k), k, succ, ih)
			}, n)
		})))

	succAdd := func(m, n *Expr) *Expr { return eq1(nat, add(app(succ, m), n), app(succ, add(m, n))) }
	must(t, env.AddTheorem(nm("SuccAdd"), nil,
		pi("m", nat, func(m *Expr) *Expr { return pi("n", nat, func(n *Expr) *Expr { return succAdd(m, n) }) }),
		lam("m", nat, func(m *Expr) *Expr {
			return lam("n", nat, func(n *Expr) *Expr {
				return natInd(func(n *Expr) *Expr { return succAdd(m, n) }, refl(app(succ, m)),
					func(k, ih *Expr) *Expr {
						return congrArg(nat, nat, add(app(succ, m), k), app(succ, add(m, k)), succ, ih)
					}, n)
			})
		})))

	comm := func(m, n *Expr) *Expr { return eq1(nat, add(m, n), add(n, m)) }
	must(t, env.AddTheorem(nm("AddComm"), nil,
		pi("m", nat, func(m *Expr) *Expr { return pi("n", nat, func(n *Expr) *Expr { return comm(m, n) }) }),
		lam("m", nat, func(m *Expr) *Expr {
			return lam("n", nat, func(n *Expr) *Expr {
				return natInd(func(n *Expr) *Expr { return comm(m, n) },
					symm(nat, add(zero, m), m, app(cn("ZeroAdd"), m)),
					func(k, ih *Expr) *Expr {
						return trans(nat, app(succ, add(m, k)), app(succ, add(k, m)), add(app(succ, k), m),
							congrArg(nat, nat, add(m, k), add(k, m), succ, ih),
							symm(nat, add(app(succ, k), m), app(succ, add(k, m)), app(cn("SuccAdd"), k, m)))
					}, n)
			})
		})))
}

// TestReverseReverse proves that reversing a list twice gives the list
// back (examples/list.gp), for lists of natural numbers.
func TestReverseReverse(t *testing.T) {
	env := theoremEnv(t)
	must(t, env.AddInductive([]string{"u"}, 1, []IndType{listType(LParam("u"))}))
	L := app(cn("List", LZero()), nat)
	nilL := app(cn("List.Nil", LZero()), nat)
	cons := func(h, t *Expr) *Expr { return app(cn("List.Cons", LZero()), nat, h, t) }
	single := func(h *Expr) *Expr { return cons(h, nilL) }
	refl := func(x *Expr) *Expr { return app(cn("Eq.Refl", LNum(1)), L, x) }
	listRec := func(level *Level, motive func(xs *Expr) *Expr, nilCase *Expr,
		consCase func(h, t, ih *Expr) *Expr, xs *Expr) *Expr {
		return app(cn("List.Rec", level, LZero()), nat,
			lam("xs", L, motive), nilCase,
			lam("h", nat, func(h *Expr) *Expr {
				return lam("t", L, func(tl *Expr) *Expr {
					return lam("ih", motive(tl), func(ih *Expr) *Expr { return consCase(h, tl, ih) })
				})
			}),
			xs)
	}
	ll := arrow(L, L)
	must(t, env.AddDefinition(nm("append"), nil, arrow(L, ll),
		lam("xs", L, func(xs *Expr) *Expr {
			return listRec(LNum(1), func(*Expr) *Expr { return ll },
				lam("ys", L, func(ys *Expr) *Expr { return ys }),
				func(h, _, ih *Expr) *Expr {
					return lam("ys", L, func(ys *Expr) *Expr { return cons(h, app(ih, ys)) })
				}, xs)
		})))
	appendL := func(xs, ys *Expr) *Expr { return app(cn("append"), xs, ys) }
	must(t, env.AddDefinition(nm("reverse"), nil, ll,
		lam("xs", L, func(xs *Expr) *Expr {
			return listRec(LNum(1), func(*Expr) *Expr { return L }, nilL,
				func(h, _, ih *Expr) *Expr { return appendL(ih, single(h)) }, xs)
		})))
	rev := func(xs *Expr) *Expr { return app(cn("reverse"), xs) }
	ind := func(motive func(xs *Expr) *Expr, nilCase *Expr, consCase func(h, t, ih *Expr) *Expr, xs *Expr) *Expr {
		return listRec(LZero(), motive, nilCase, consCase, xs)
	}
	thm := func(name string, ty, val *Expr) {
		t.Helper()
		must(t, env.AddTheorem(nm(name), nil, ty, val))
	}
	consF := func(h *Expr) *Expr { return lam("l", L, func(l *Expr) *Expr { return cons(h, l) }) }

	appendNil := func(xs *Expr) *Expr { return eq1(L, appendL(xs, nilL), xs) }
	thm("AppendNil", pi("xs", L, appendNil), lam("xs", L, func(xs *Expr) *Expr {
		return ind(appendNil, refl(nilL), func(h, tl, ih *Expr) *Expr {
			return congrArg(L, L, appendL(tl, nilL), tl, consF(h), ih)
		}, xs)
	}))

	assoc := func(xs, ys, zs *Expr) *Expr {
		return eq1(L, appendL(appendL(xs, ys), zs), appendL(xs, appendL(ys, zs)))
	}
	thm("AppendAssoc",
		pi("xs", L, func(xs *Expr) *Expr {
			return pi("ys", L, func(ys *Expr) *Expr {
				return pi("zs", L, func(zs *Expr) *Expr { return assoc(xs, ys, zs) })
			})
		}),
		lam("xs", L, func(xs *Expr) *Expr {
			return lam("ys", L, func(ys *Expr) *Expr {
				return lam("zs", L, func(zs *Expr) *Expr {
					return ind(func(xs *Expr) *Expr { return assoc(xs, ys, zs) }, refl(appendL(ys, zs)),
						func(h, tl, ih *Expr) *Expr {
							return congrArg(L, L, appendL(appendL(tl, ys), zs), appendL(tl, appendL(ys, zs)), consF(h), ih)
						}, xs)
				})
			})
		}))

	revAppend := func(xs, ys *Expr) *Expr { return eq1(L, rev(appendL(xs, ys)), appendL(rev(ys), rev(xs))) }
	thm("ReverseAppend",
		pi("xs", L, func(xs *Expr) *Expr {
			return pi("ys", L, func(ys *Expr) *Expr { return revAppend(xs, ys) })
		}),
		lam("xs", L, func(xs *Expr) *Expr {
			return lam("ys", L, func(ys *Expr) *Expr {
				return ind(func(xs *Expr) *Expr { return revAppend(xs, ys) },
					symm(L, appendL(rev(ys), nilL), rev(ys), app(cn("AppendNil"), rev(ys))),
					func(h, tl, ih *Expr) *Expr {
						snoc := lam("l", L, func(l *Expr) *Expr { return appendL(l, single(h)) })
						return trans(L,
							appendL(rev(appendL(tl, ys)), single(h)),
							appendL(appendL(rev(ys), rev(tl)), single(h)),
							appendL(rev(ys), appendL(rev(tl), single(h))),
							congrArg(L, L, rev(appendL(tl, ys)), appendL(rev(ys), rev(tl)), snoc, ih),
							app(cn("AppendAssoc"), rev(ys), rev(tl), single(h)))
					}, xs)
			})
		}))

	revRev := func(xs *Expr) *Expr { return eq1(L, rev(rev(xs)), xs) }
	thm("ReverseReverse", pi("xs", L, revRev), lam("xs", L, func(xs *Expr) *Expr {
		return ind(revRev, refl(nilL), func(h, tl, ih *Expr) *Expr {
			pre := lam("l", L, func(l *Expr) *Expr { return appendL(rev(single(h)), l) })
			return trans(L,
				rev(appendL(rev(tl), single(h))),
				appendL(rev(single(h)), rev(rev(tl))),
				cons(h, tl),
				app(cn("ReverseAppend"), rev(tl), single(h)),
				congrArg(L, L, rev(rev(tl)), tl, pre, ih))
		}, xs)
	}))
}

// TestParity proves isEven(n) == true → Even(n) and isOdd(n) == true →
// Odd(n) by one induction (examples/parity.gp). The mutual recursion of
// isEven and isOdd is compiled to one recursion computing both, as the
// elaborator will do.
func TestParity(t *testing.T) {
	env := theoremEnv(t)
	must(t, env.AddInductive(nil, 0, evenOdd()))
	prod := cn("Prod")
	must(t, env.AddInductive(nil, 2, []IndType{{nm("Prod"),
		arrow(typ, arrow(typ, typ)),
		[]Ctor{{nm("Prod", "Mk"), ipi("A", typ, func(a *Expr) *Expr {
			return ipi("B", typ, func(b *Expr) *Expr {
				return arrow(a, arrow(b, app(prod, a, b)))
			})
		})}}}}))
	tru, fls := Const(boolTrue), Const(boolFalse)
	pb := app(prod, bool_, bool_)
	mkPair := func(a, b *Expr) *Expr { return app(cn("Prod.Mk"), bool_, bool_, a, b) }
	must(t, env.AddDefinition(nm("parity"), nil, arrow(nat, pb), lam("n", nat, func(n *Expr) *Expr {
		return app(Const(natName.Append("Rec"), LNum(1)),
			lam("_", nat, func(*Expr) *Expr { return pb }),
			mkPair(tru, fls),
			lam("k", nat, func(*Expr) *Expr {
				return lam("ih", pb, func(ih *Expr) *Expr {
					return mkPair(Proj(nm("Prod"), 1, ih), Proj(nm("Prod"), 0, ih))
				})
			}),
			n)
	})))
	isEven := func(n *Expr) *Expr { return Proj(nm("Prod"), 0, app(cn("parity"), n)) }
	isOdd := func(n *Expr) *Expr { return Proj(nm("Prod"), 1, app(cn("parity"), n)) }
	even := func(n *Expr) *Expr { return app(cn("Even"), n) }
	odd := func(n *Expr) *Expr { return app(cn("Odd"), n) }
	evenPart := func(n *Expr) *Expr { return arrow(eq1(bool_, isEven(n), tru), even(n)) }
	oddPart := func(n *Expr) *Expr { return arrow(eq1(bool_, isOdd(n), tru), odd(n)) }
	both := func(n *Expr) *Expr { return and(evenPart(n), oddPart(n)) }
	andMk := func(n, l, r *Expr) *Expr { return app(cn("And.Mk"), evenPart(n), oddPart(n), l, r) }

	// false == true proves anything: transport True.Intro along h to
	// Bool.Rec(True, False, true), which is False.
	absurd := func(h, goal *Expr) *Expr {
		tb := lam("b", bool_, func(b *Expr) *Expr {
			return app(cn("Bool.Rec", LNum(1)), lam("_", bool_, func(*Expr) *Expr { return prop }), true_, false_, b)
		})
		motive := lam("b", bool_, func(b *Expr) *Expr {
			return lam("_", eq1(bool_, fls, b), func(*Expr) *Expr { return app(tb, b) })
		})
		f := app(cn("Eq.Rec", LZero(), LNum(1)), bool_, fls, motive, cn("True.Intro"), tru, h)
		return app(cn("False.Rec", LZero()), lam("_", false_, func(*Expr) *Expr { return goal }), f)
	}
	base := andMk(zero,
		lam("h", eq1(bool_, isEven(zero), tru), func(*Expr) *Expr { return cn("Even.Zero") }),
		lam("h", eq1(bool_, isOdd(zero), tru), func(h *Expr) *Expr { return absurd(h, odd(zero)) }))
	proof := lam("n", nat, func(n *Expr) *Expr {
		return natInd(both, base, func(k, ih *Expr) *Expr {
			sk := app(succ, k)
			return andMk(sk,
				lam("h", eq1(bool_, isEven(sk), tru), func(h *Expr) *Expr {
					return app(cn("Even.Succ"), k, app(Proj(nm("And"), 1, ih), h))
				}),
				lam("h", eq1(bool_, isOdd(sk), tru), func(h *Expr) *Expr {
					return app(cn("Odd.Succ"), k, app(Proj(nm("And"), 0, ih), h))
				}))
		}, n)
	})
	must(t, env.AddTheorem(nm("ParityCorrect"), nil, pi("n", nat, both), proof))

	// Even(10) by computation: isEven(10) reduces to true.
	ten := NatLitU(10)
	must(t, env.AddTheorem(nm("EvenTen"), nil, even(ten),
		app(Proj(nm("And"), 0, app(cn("ParityCorrect"), ten)), app(cn("Eq.Refl", LNum(1)), bool_, tru))))
	// Even(9) is not provable that way.
	nine := NatLitU(9)
	mustFail(t, env.AddTheorem(nm("EvenNine"), nil, even(nine),
		app(Proj(nm("And"), 0, app(cn("ParityCorrect"), nine)), app(cn("Eq.Refl", LNum(1)), bool_, tru))),
		"wrong type")
}
