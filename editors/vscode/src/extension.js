// Blue Language Extension for Antigravity, VS Code, and Cursor
// Launches `blue-lsp` over stdio when a `.blue` file is opened.
const vscode = require('vscode');
const { spawn } = require('node:child_process');

let lspProc = null;

function activate(context) {
  const binPath = vscode.workspace.getConfiguration('blue').get('lsp.path', 'blue-lsp');
  const out = vscode.window.createOutputChannel('Blue Language Server');
  context.subscriptions.push(out);

  try {
    lspProc = spawn(binPath, [], { stdio: ['pipe', 'pipe', 'pipe'] });
    lspProc.on('error', (err) => {
      out.appendLine(`blue-lsp not found at '${binPath}' (${err.message}); syntax highlighting active.`);
    });
  } catch (err) {
    out.appendLine(`Failed to start blue-lsp: ${err.message}`);
  }
}

function deactivate() {
  if (lspProc && !lspProc.killed) {
    lspProc.kill();
  }
}

module.exports = { activate, deactivate };
