// errorcheck

package p

// §5.7: comparisons do not associate.
func chain(a, b, c Nat) Prop {
    a == b == c                               // ERROR "do not associate"
}

// §5.11: if is an expression, so else is required.
func noElse(n Nat) Nat {
    if n == 0 { 1 }                           // ERROR "else"
}

// §5.3: parameters are all named or all unnamed.
func mixed(a, b Nat, Nat) Nat { a }           // ERROR "mixed named and unnamed"

// §5.6: one bracket list is all positional or all keyed.
func idf[A Type](x A) A { x }
func keyed() Nat { idf[A: Nat, Nat](0) }      // ERROR "positional and keyed"

// §4.5: reserved Go keywords without a meaning.
func jump(n Nat) Nat {
    goto end                                  // ERROR "goto"
}

// §4.5: keywords are not identifiers.
func type() Nat { 0 }                         // ERROR "unexpected type"

// §5.11: no fallthrough.
func fall(n Nat) Nat {
    switch n {
    case Zero:    fallthrough                 // ERROR "fallthrough"
    case Succ(k): k
    }
}

// §5.2: Level is only the type of a bracket parameter, before the others.
func levelParam(u Level) Nat { 0 }            // ERROR "Level may only"
func levelResult[u Level]() Level { 0 }       // ERROR "Level may only"
func levelExpr() Prop { Level -> Prop }       // ERROR "Level may only"
func levelLate[A Type, u Level](x A) A { x }  // ERROR "level parameters must come first"

// §4.3: the opening brace must be on the same line.
func brace(n Nat) Nat                         // ERROR "newline before {|missing function body"
{
    n
}
