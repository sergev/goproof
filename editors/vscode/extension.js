// The Goproof extension: it runs goproof lsp (doc/Editor.md) and shows
// the proof state at the cursor in a panel beside the editor.
'use strict';

const vscode = require('vscode');
const { LanguageClient } = require('vscode-languageclient/node');

let client;
let panel;
let timer;
let generation = 0;

function activate(context) {
  client = startClient();
  context.subscriptions.push(
    vscode.commands.registerCommand('goproof.showGoals', () => showGoals()),
    vscode.commands.registerCommand('goproof.restartServer', async () => {
      await client.stop();
      client = startClient();
    }),
    vscode.window.onDidChangeTextEditorSelection((e) => schedule(e.textEditor)),
    vscode.window.onDidChangeActiveTextEditor((editor) => schedule(editor)),
    vscode.workspace.onDidChangeTextDocument((e) => {
      const editor = vscode.window.activeTextEditor;
      if (editor && e.document === editor.document) {
        schedule(editor);
      }
    }),
  );
  const config = vscode.workspace.getConfiguration('goproof');
  const editor = vscode.window.activeTextEditor;
  if (config.get('showGoalsOnOpen') && editor && isGoproof(editor.document)) {
    showGoals();
  } else if (config.get('showGoalsOnOpen')) {
    const sub = vscode.workspace.onDidOpenTextDocument((doc) => {
      if (isGoproof(doc)) {
        sub.dispose();
        showGoals();
      }
    });
    context.subscriptions.push(sub);
  }
}

function deactivate() {
  return client ? client.stop() : undefined;
}

function isGoproof(doc) {
  return doc.languageId === 'goproof';
}

// startClient starts goproof lsp. The client restarts it if it exits.
function startClient() {
  const config = vscode.workspace.getConfiguration('goproof');
  const command = config.get('path') || 'goproof';
  const args = ['lsp', ...(config.get('serverArgs') || [])];
  const serverOptions = { run: { command, args }, debug: { command, args } };
  const clientOptions = {
    documentSelector: [{ scheme: 'file', language: 'goproof' }],
    synchronize: { fileEvents: vscode.workspace.createFileSystemWatcher('**/*.gp') },
  };
  const c = new LanguageClient('goproof', 'Goproof', serverOptions, clientOptions);
  c.start();
  return c;
}

// showGoals opens the goal panel beside the editor.
function showGoals() {
  if (panel) {
    panel.reveal(vscode.ViewColumn.Beside, true);
  } else {
    panel = vscode.window.createWebviewPanel('goproofGoals', 'Goals', { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true }, {});
    panel.onDidDispose(() => { panel = undefined; });
  }
  schedule(vscode.window.activeTextEditor);
}

// schedule updates the panel shortly, so that typing sends few requests.
function schedule(editor) {
  if (!panel || !editor || !isGoproof(editor.document)) {
    return;
  }
  clearTimeout(timer);
  timer = setTimeout(() => update(editor), 100);
}

async function update(editor) {
  const gen = ++generation;
  const params = {
    textDocument: { uri: editor.document.uri.toString() },
    position: editor.selection.active,
  };
  let result;
  try {
    await client.start();
    result = await client.sendRequest('goproof/goals', params);
  } catch (err) {
    result = { error: String(err) };
  }
  if (gen !== generation || !panel) {
    return; // a newer update is on its way
  }
  panel.webview.html = render(result);
}

function escape(s) {
  return s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
}

// render shows the goals before and after the tactic at the cursor.
function render(result) {
  let body;
  if (!result) {
    body = '<p class="none">No proof at the cursor.</p>';
  } else if (result.error) {
    body = `<p class="error">${escape(result.error)}</p>`;
  } else {
    const goals = (label, list) => {
      if (list.length === 0) {
        return `<h3>${label}</h3><p class="none">No goals.</p>`;
      }
      const n = list.length === 1 ? '1 goal' : `${list.length} goals`;
      return `<h3>${label}: ${n}</h3>` + list.map((g) => `<pre>${escape(g.replace(/^\|- /m, '⊢ '))}</pre>`).join('');
    };
    body = goals('Before', result.before);
    body += result.failed ? '<p class="error">The tactic failed.</p>' : goals('After', result.after);
  }
  return `<!DOCTYPE html>
<html>
<head>
<meta charset="UTF-8">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline';">
<style>
body { font-family: var(--vscode-font-family); color: var(--vscode-foreground); }
pre { font-family: var(--vscode-editor-font-family); font-size: var(--vscode-editor-font-size);
      background: var(--vscode-textCodeBlock-background); padding: 0.5em; white-space: pre-wrap; }
h3 { font-weight: normal; opacity: 0.8; margin: 0.8em 0 0.3em; }
.none { opacity: 0.6; }
.error { color: var(--vscode-errorForeground); }
</style>
</head>
<body>${body}</body>
</html>`;
}

module.exports = { activate, deactivate };
