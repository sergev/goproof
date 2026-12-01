// errorcheck

package p

// §3.1: only Latin, Greek, and Cyrillic letters, plus mathematical letters.
func cjk(数 Nat) Nat { 0 }                    // ERROR "letter .* not allowed in identifiers"

// §4.4: a prime must not be followed directly by a letter.
func prime(x' Nat) Nat { x'a' }               // ERROR "after a prime"

// §4.6: reserved characters, and symbols that are not operators.
func reserved(x Nat) Nat { x? }               // ERROR "invalid character"
func compose(f, g func(Nat) Nat) Nat { (f ∘ g)(0) }   // ERROR "invalid character"

// §4.7: no legacy octal, no floating-point literals.
func octal() Nat { 0755 }                     // ERROR "octal"
func float() Nat { 1.5 }                      // ERROR "floating-point"
