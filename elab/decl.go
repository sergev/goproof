package elab

// elabGroup elaborates a group of declarations and adds them to the
// environment.
func (c *checker) elabGroup(g *group) {
	for _, d := range g.decls {
		d.obj.state = stateDone
	}
}
