// errorcheck

package p

// trace reports the proof state as a note, and changes nothing (§7.4).

theorem One(a, b Prop, ha a, hb b) a && b {
	trace // NOTE "trace: 1 goal"
	constructor
	trace // NOTE "trace: 2 goals"
	exact ha
	exact hb
	trace // NOTE "trace: no goals"
}
