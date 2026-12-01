// errorcheck

package p

var [B Type]

func shadow(B Nat) Nat { B } // ERROR "parameter B shadows variable B"

var k Nat

func bodyOnly() Nat { k } // ERROR "variable k is used only in the body"

var k Nat // ERROR "variable k redeclared"

var bad Undefined // ERROR "undefined: Undefined"

func usesBad() Prop { bad == bad }

var [v Level]

func levelBody() Prop { forall(x Sort(v)) True } // ERROR "variable v is used only in the body"
