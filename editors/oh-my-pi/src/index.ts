/**
 * Official `oh-my-pi` (`omp`) IDE & Agent Extension for Blue (`https://proven.blue`).
 *
 * Bridges the `blue` compiler CLI (`blue check`, `blue verify --json`, `blue profile`,
 * `blue test`, `blue fmt`, `blue lint`, `blue migrate`, `blue build`) and `blue-lsp`
 * directly into `oh-my-pi`'s native tool & post-edit diagnostic loop.
 */

import { execFile } from 'node:child_process';
import { promisify } from 'node:util';

const execFileAsync = promisify(execFile);

export interface OmpToolContent {
  type: 'text';
  text: string;
}

export interface OmpToolResult {
  content: OmpToolContent[];
  isError?: boolean;
}

export interface OmpToolDefinition {
  name: string;
  label: string;
  description: string;
  parameters: Record<string, unknown>;
  execute: (args: Record<string, unknown>) => Promise<OmpToolResult>;
}

export interface ExtensionAPI {
  registerTool: (tool: OmpToolDefinition) => void;
  on?: (event: string, handler: (payload: Record<string, unknown>) => Promise<void> | void) => void;
}

async function runBlueCli(args: string[]): Promise<OmpToolResult> {
  const bin = process.env.BLUE_CLI_PATH || 'blue';
  try {
    const { stdout, stderr } = await execFileAsync(bin, args, {
      timeout: 30_000,
      maxBuffer: 4 * 1024 * 1024
    });
    const out = [stdout.trim(), stderr.trim()].filter(Boolean).join('\n');
    return {
      content: [{ type: 'text', text: out || `blue ${args.join(' ')}: OK` }]
    };
  } catch (err: unknown) {
    const e = err as { stdout?: string; stderr?: string; message?: string };
    const detail = [e.stdout?.trim(), e.stderr?.trim(), e.message].filter(Boolean).join('\n');
    return {
      isError: true,
      content: [{ type: 'text', text: detail || `blue ${args.join(' ')} failed` }]
    };
  }
}

export default function registerBlueOhMyPiExtension(pi: ExtensionAPI): void {
  pi.registerTool({
    name: 'blue_check',
    label: 'Blue Type, Capability & Linear UTXO Check',
    description:
      'Run sub-millisecond syntax, Blood needs/fails capability effect checking, linear struct single-spend verification, and BLUE-L001..L007 lints on a .blue file.',
    parameters: {
      type: 'object',
      properties: {
        path: {
          type: 'string',
          description: 'Path to the .blue smart-coin source file.'
        }
      },
      required: ['path']
    },
    async execute(args) {
      const target = String(args.path || '');
      const checkRes = await runBlueCli(['check', target]);
      if (checkRes.isError) return checkRes;
      const lintRes = await runBlueCli(['lint', target]);
      return {
        isError: lintRes.isError,
        content: [
          {
            type: 'text',
            text: `${checkRes.content[0].text}\n${lintRes.content[0].text}`.trim()
          }
        ]
      };
    }
  });

  pi.registerTool({
    name: 'blue_verify_z3',
    label: 'Blue Z3 Formal Verifier & Translation Proof',
    description:
      'Run deterministic Z3 (:rlimit 500000) formal theorem verification, Layer-1 adversarial ClvmVal crash-subsumption guard erasure, and E-Graph translation validation on a .blue module.',
    parameters: {
      type: 'object',
      properties: {
        path: {
          type: 'string',
          description: 'Path to the .blue smart-coin source file.'
        },
        json: {
          type: 'boolean',
          description: 'Emit structured JSON proof telemetry including SHA-256 SMT-LIB2 translation receipt.'
        }
      },
      required: ['path']
    },
    async execute(args) {
      const cliArgs = ['verify'];
      if (args.json !== false) cliArgs.push('--json');
      cliArgs.push(String(args.path || ''));
      return runBlueCli(cliArgs);
    }
  });

  pi.registerTool({
    name: 'blue_profile_mempool',
    label: 'Blue Chia CLVM Mempool Cost Profiler',
    description:
      'Profile compiled Chia CLVM bytecode size, 12,000/byte generator cost, clvmr 0.22.0 opcode execution cost, and Kraft-6 Huffman variable paths.',
    parameters: {
      type: 'object',
      properties: {
        path: {
          type: 'string',
          description: 'Path to the .blue smart-coin source file.'
        },
        opt: {
          type: 'string',
          enum: ['mempool', 'size', 'exec'],
          description: 'Two-Sorted E-Graph extraction objective (default: mempool).'
        }
      },
      required: ['path']
    },
    async execute(args) {
      const opt = String(args.opt || 'mempool');
      return runBlueCli(['profile', String(args.path || ''), '--opt', opt]);
    }
  });

  pi.registerTool({
    name: 'blue_test',
    label: 'Blue Inline Consensus VM Test Runner',
    description:
      'Execute inline test and #[should_fail] blocks inside a .blue module on the Chia clvmr 0.22.0 consensus VM.',
    parameters: {
      type: 'object',
      properties: {
        path: {
          type: 'string',
          description: 'Path to the .blue file containing test blocks.'
        }
      },
      required: ['path']
    },
    async execute(args) {
      return runBlueCli(['test', String(args.path || '')]);
    }
  });

  pi.registerTool({
    name: 'blue_format',
    label: 'Blue Canonical Formatter (blue-fmt)',
    description:
      'Format a .blue file in place with lossless comment preservation and fail-closed AST round-trip verification.',
    parameters: {
      type: 'object',
      properties: {
        path: {
          type: 'string',
          description: 'Path to the .blue file to format.'
        }
      },
      required: ['path']
    },
    async execute(args) {
      return runBlueCli(['fmt', String(args.path || '')]);
    }
  });

  pi.registerTool({
    name: 'blue_migrate_contract',
    label: 'Chialisp & Rue to Blue Migrator',
    description:
      'Migrate a native Chialisp (.clsp, .clib, .clinc) or Rue (.rue) smart-coin file or directory to idiomatic, Z3-verified .blue with inferred #[curried], Chia-domain types, Blood needs/fails capabilities, and optional clvmr 0.22.0 parity verification.',
    parameters: {
      type: 'object',
      properties: {
        path: {
          type: 'string',
          description: 'Path to the input .clsp, .clib, .clinc, .rue file, or directory.'
        },
        out: {
          type: 'string',
          description: 'Optional output .blue file or directory path.'
        },
        from: {
          type: 'string',
          enum: ['auto', 'chialisp', 'rue'],
          description: 'Source dialect (default: auto).'
        },
        verify_equiv: {
          type: 'boolean',
          description: 'Compile with Z3 + E-Graph and verify clvmr 0.22.0 parity against sibling .clsp.hex if present.'
        }
      },
      required: ['path']
    },
    async execute(args) {
      const cliArgs = ['migrate', String(args.path || '')];
      if (typeof args.out === 'string' && args.out.trim()) {
        cliArgs.push('-o', args.out.trim());
      }
      if (typeof args.from === 'string' && args.from.trim()) {
        cliArgs.push('--from', args.from.trim());
      }
      if (args.verify_equiv === true) {
        cliArgs.push('--verify-equiv');
      }
      return runBlueCli(cliArgs);
    }
  });

  pi.registerTool({
    name: 'blue_migrate_rue',
    label: 'Chialisp & Rue to Blue AST Migrator (Legacy Alias)',
    description:
      'Migrate a .clsp, .clib, or .rue smart-coin module to idiomatic .blue, eliminating unchecked_cast::<T> and inferring Blood needs/fails capability headers.',
    parameters: {
      type: 'object',
      properties: {
        path: {
          type: 'string',
          description: 'Path to the input .clsp, .clib, or .rue source file.'
        }
      },
      required: ['path']
    },
    async execute(args) {
      return runBlueCli(['migrate', String(args.path || '')]);
    }
  });

  // Optional post-edit hook for oh-my-pi hash-anchored edit sessions
  if (typeof pi.on === 'function') {
    pi.on('file_modified', async (event) => {
      const filePath = typeof event?.path === 'string' ? event.path : '';
      if (filePath.endsWith('.blue')) {
        await runBlueCli(['check', filePath]);
      }
    });
  }
}
