// A smoke test of goproof lsp through vscode-jsonrpc, the protocol library
// of the VS Code client: it opens examples/exercises/sort.gp and asks for
// diagnostics, goals, hover, and completion.
// Usage: node test/smoke.js [path to goproof]
'use strict';

const assert = require('assert');
const cp = require('child_process');
const fs = require('fs');
const path = require('path');
const url = require('url');
const rpc = require('vscode-jsonrpc/node');

const root = path.resolve(__dirname, '../../..');
const goproof = process.argv[2] || path.join(root, 'goproof');
const file = path.join(root, 'examples/exercises/sort.gp');
const uri = url.pathToFileURL(file).toString();
const text = fs.readFileSync(file, 'utf8');

function positionOf(marker, delta) {
  const i = text.indexOf(marker) + delta;
  const before = text.slice(0, i).split('\n');
  return { line: before.length - 1, character: before[before.length - 1].length };
}

async function main() {
  const server = cp.spawn(goproof, ['lsp', '-cache=false'], { stdio: ['pipe', 'pipe', 'inherit'] });
  const conn = rpc.createMessageConnection(new rpc.StreamMessageReader(server.stdout), new rpc.StreamMessageWriter(server.stdin));
  const diagnostics = new Promise((resolve) => {
    conn.onNotification('textDocument/publishDiagnostics', (p) => { if (p.uri === uri) resolve(p.diagnostics); });
  });
  conn.listen();
  const init = await conn.sendRequest('initialize', {
    processId: process.pid, rootUri: url.pathToFileURL(root).toString(),
    capabilities: { general: { positionEncodings: ['utf-16'] } },
  });
  assert.strictEqual(init.serverInfo.name, 'goproof');
  assert.ok(init.capabilities.hoverProvider && init.capabilities.completionProvider);
  conn.sendNotification('initialized', {});
  conn.sendNotification('textDocument/didOpen', { textDocument: { uri, languageId: 'goproof', version: 1, text } });

  const ds = await diagnostics;
  assert.deepStrictEqual(ds, [], 'no diagnostics');

  const goals = await conn.sendRequest('goproof/goals', { textDocument: { uri }, position: positionOf('simp insert, h', 1) });
  assert.ok(goals && goals.before.length === 1 && goals.before[0].includes('|- '), 'goals: ' + JSON.stringify(goals));

  const hover = await conn.sendRequest('textDocument/hover', { textDocument: { uri }, position: positionOf('list.Perm', 6) });
  assert.ok(hover && hover.contents.value.includes('Perm'), 'hover: ' + JSON.stringify(hover));

  const completion = await conn.sendRequest('textDocument/completion', { textDocument: { uri }, position: positionOf('list.Perm', 5) });
  assert.ok(completion.items.some((it) => it.label === 'Perm'), 'completion');

  await conn.sendRequest('shutdown');
  conn.sendNotification('exit');
  const code = await new Promise((resolve) => server.on('exit', resolve));
  assert.strictEqual(code, 0, 'exit status');
  console.log('ok');
}

main().catch((err) => { console.error(err); process.exit(1); });
