# Goproof for VS Code

This extension supports the Goproof proof assistant in VS Code. It runs `goproof lsp`, the language server described in [doc/Editor.md](../../doc/Editor.md), which gives:

- syntax highlighting of `.gp` files;
- errors and warnings as you type;
- the **goal panel**: the goals before and after the tactic at the cursor;
- the type and documentation of a name on hover, and go to definition, also into the standard library;
- completion of names, fields, methods, hypotheses, and tactics;
- formatting with `goproof fmt`, on save by default.

## Installing

1. Install `goproof` on your `PATH`: `make install` in the repository puts it in `~/.local/bin`.
2. Build the extension, which needs Node.js and npm: `make vscode` in the repository writes `editors/vscode/goproof-<version>.vsix`.
3. Install it: `code --install-extension editors/vscode/goproof-<version>.vsix`, or *Extensions: Install from VSIX…* in VS Code.

## Settings

| Setting | Default | Meaning |
|:---|:---|:---|
| `goproof.path` | `goproof` | the `goproof` command |
| `goproof.serverArgs` | `[]` | options of `goproof lsp`, as `-maxmem=2GiB` or `-timeout=30s` |
| `goproof.showGoalsOnOpen` | `true` | open the goal panel with the first Goproof file |

The commands *Goproof: Show Goals* and *Goproof: Restart Language Server* are in the command palette.

## Checking by hand

`npm test` runs `goproof lsp` through the protocol library of the VS Code client. What it cannot see, check by hand after a change to the extension:

1. Open the repository's `examples/` folder in VS Code with the extension installed.
2. Open `exercises/sort.gp`: keywords, tactics, comments, and strings are highlighted, and the goal panel opens beside the editor.
3. Move the cursor through the proof of `InsertPerm`: the panel shows the goals before and after each tactic, and "No proof at the cursor." outside proofs.
4. Change `exact list.PermRefl(_)` to `exact list.PermRefl(x)`: an error appears within a second, with the goal in its notes; undo, and it goes away.
5. Hover over `list.Perm`: its type and documentation. Go to its definition: a read-only copy of `std/list/perm.gp` opens.
6. Type `xs.` in a proof with a list hypothesis `xs`: completion offers `Length`, `Reverse`, and the other list methods.
7. Misindent a line and save: it is formatted.
