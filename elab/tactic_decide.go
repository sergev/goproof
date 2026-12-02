package elab

import (
	"slices"
	"strings"

	"goproof/kernel"
	"goproof/syntax"
)

// decideTactic closes a decidable target by evaluating its decision with
// kernel reduction (§7.8). The proof OfDecideEqTrue(inst, Eq.Refl) makes
// the kernel evaluate it again.
func (e *elab) decideTactic(st *proofState, pos syntax.Pos) {
	g := st.goals[0]
	P := e.target(g)
	if e.hasMeta(P) {
		e.tfail(st, pos, "decide: the target %s is not known", e.str(P))
	}
	var inst *kernel.Expr
	e.inGoal(g, func() { _, inst, _ = e.resolveNow(pos, "Decidable", P) })
	if inst == nil {
		e.tfail(st, pos, "decide: %s is not decidable: no instance of Decidable[%s]", e.str(P), e.str(P))
	}
	inst = e.instantiate(inst)
	w := e.whnf(pos, kernel.App(preludeConst("decide"), P, inst))
	switch {
	case isPrelude(w, "Bool.true"):
		refl := kernel.App(preludeConst("Eq.Refl", kernel.LNum(1)), boolType, preludeConst("Bool.true"))
		e.close(st, kernel.App(preludeConst("OfDecideEqTrue"), P, inst, refl))
	case isPrelude(w, "Bool.false"):
		e.tfail(st, pos, "decide: %s is false", e.str(P))
	default:
		var locals []string
		forEachExpr(P, func(x *kernel.Expr) bool {
			if x.Kind() == kernel.KFVar && !slices.Contains(locals, x.Name()) {
				locals = append(locals, x.Name())
			}
			return x.HasFVar()
		})
		if len(locals) > 0 {
			e.tfail(st, pos, "decide: the decision of %s does not evaluate: it depends on %s", e.str(P), strings.Join(locals, ", "))
		}
		e.tfail(st, pos, "decide: the decision of %s does not evaluate to true or false: it stops at an axiom or an opaque term", e.str(P))
	}
}
