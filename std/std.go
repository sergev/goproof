// Package std embeds the standard library's source, starting with the
// prelude (spec §6.13).
package std

import "embed"

// Prelude holds the files of the package std/prelude.
//
//go:embed prelude/*.gp
var Prelude embed.FS

// FS holds the standard library: a directory per package, as "nat" for
// the package std/nat.
//
//go:embed */*.gp
var FS embed.FS
