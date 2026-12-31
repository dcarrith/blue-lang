//! `blue-lsp` binary entrypoint — Language Server Protocol over `stdin`/`stdout`.

use blue_lsp::BlueLanguageServer;
use std::io;

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut server = BlueLanguageServer::new();
    if let Err(err) = server.run_stdio(stdin.lock(), stdout.lock()) {
        eprintln!("blue-lsp error: {err}");
        std::process::exit(1);
    }
}
