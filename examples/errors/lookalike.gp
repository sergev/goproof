// errorcheck

package p

// §4.4.1: an identifier that mixes Cyrillic with Latin letters.
func nаt(x Nat) Nat { x }                    // WARNING "mixes Cyrillic"

// §4.4.1: identifiers that look the same: Latin cop and Cyrillic сор.
func cop(x Nat) Nat { x }
func сор(x Nat) Nat { x }                    // WARNING "looks like cop"

// §4.4.1: plain x and mathematical bold 𝐱.
func bold(x, 𝐱 Nat) Nat { x }           // WARNING "looks like x"
