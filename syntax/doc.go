// Package syntax is the frontend of Goproof: source positions, the lexer,
// the AST, and the parser (doc/Language_Specification.md, §3–§7). The AST is described in
// doc/ast.asdl.
//
// Nothing here is trusted. The elaborator translates the AST into kernel
// terms, and the kernel checks them.
package syntax
