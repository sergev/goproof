package elab

import (
	"errors"
	"time"

	"goproof/kernel"
	"goproof/syntax"
)

// interrupted stops the check of a package: Config.Interrupt failed, as
// when the memory limit is exceeded. It passes through the recovery of
// declarations, up to Check.
type interrupted struct {
	err error
	pos syntax.Pos // the tactic, directive, or declaration running
}

// at makes pos the active position, and returns a function that restores
// the previous one.
func (c *checker) at(pos syntax.Pos) func() {
	old := c.active
	c.active = pos
	return func() { c.active = old }
}

// timed starts timing a declaration or directive for Config.Begin and
// Config.Time, and returns a function that stops it.
func (c *checker) timed(pos syntax.Pos, name string) func() {
	if c.conf.Begin != nil {
		c.conf.Begin()
	}
	if c.conf.Time == nil {
		return func() {}
	}
	start := time.Now()
	return func() { c.conf.Time(pos, name, time.Since(start)) }
}

// poll stops the check if Config.Interrupt fails.
func (c *checker) poll() {
	if c.conf.Interrupt == nil {
		return
	}
	if err := c.conf.Interrupt(); err != nil {
		panic(interrupted{err, c.active})
	}
}

// stopIfInterrupted stops the check if err is a kernel check that the
// interrupt stopped.
func (c *checker) stopIfInterrupted(err error) {
	var ke *kernel.Error
	if errors.As(err, &ke) && ke.Cause != nil {
		panic(interrupted{ke.Cause, c.active})
	}
}

// stopped reports an interruption, recovered at the end of Check.
func (c *checker) stopped() {
	r := recover()
	if r == nil {
		return
	}
	in, ok := r.(interrupted)
	if !ok {
		panic(r)
	}
	c.pkg.Interrupted = true
	pos := in.pos
	if !pos.IsValid() && len(c.files) > 0 {
		pos = c.files[0].Pos()
	}
	c.diags.Errorf(pos, "%v", in.err)
}
