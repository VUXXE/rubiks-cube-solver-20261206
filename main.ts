import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { brotliDecompressSync } from 'node:zlib';

const FACE_NAMES = 'URFDLB';
const MOVE_NAMES = [
  'U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'",
  'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'",
];

const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const CC = [[0, 1, 2], [0, 2, 4], [0, 4, 5], [0, 5, 1], [3, 2, 1], [3, 4, 2], [3, 5, 4], [3, 1, 5]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const EC = [[0, 1], [0, 2], [0, 4], [0, 5], [3, 1], [3, 2], [3, 4], [3, 5], [2, 1], [2, 4], [5, 4], [5, 1]];

const BCP = [[3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3], [1, 5, 2, 3, 0, 4, 6, 7], [0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6]];
const BCO = [[0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [1, 2, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1]];
const BEP = [[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7]];
const BEO = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]];

interface Cubie {
  cp: Uint8Array;
  co: Uint8Array;
  ep: Uint8Array;
  eo: Uint8Array;
}

function mulCubie(a: Cubie, b: Cubie): Cubie {
  const cp = new Uint8Array(8);
  const co = new Uint8Array(8);
  const ep = new Uint8Array(12);
  const eo = new Uint8Array(12);
  for (let i = 0; i < 8; i++) {
    const j = b.cp[i];
    cp[i] = a.cp[j];
    co[i] = (a.co[j] + b.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    const j = b.ep[i];
    ep[i] = a.ep[j];
    eo[i] = a.eo[j] ^ b.eo[i];
  }
  return { cp, co, ep, eo };
}

const MOVES: Cubie[] = [];
for (let f = 0; f < 6; f++) {
  const base: Cubie = {
    cp: new Uint8Array(BCP[f]),
    co: new Uint8Array(BCO[f]),
    ep: new Uint8Array(BEP[f]),
    eo: new Uint8Array(BEO[f]),
  };
  let cur: Cubie = {
    cp: new Uint8Array([0, 1, 2, 3, 4, 5, 6, 7]),
    co: new Uint8Array(8),
    ep: new Uint8Array([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
    eo: new Uint8Array(12),
  };
  for (let p = 0; p < 3; p++) {
    cur = mulCubie(cur, base);
    MOVES.push(cur);
  }
}

function parity(p: Uint8Array, n: number): number {
  let v = 0;
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      if (p[i] > p[j]) v ^= 1;
    }
  }
  return v;
}

function validateCube(c: Cubie): void {
  let cm = 0, cs = 0, em = 0, es = 0;
  for (let i = 0; i < 8; i++) {
    const p = c.cp[i], o = c.co[i];
    if (p > 7 || (cm & (1 << p)) || o > 2) throw new Error('Invalid corner');
    cm |= 1 << p;
    cs += o;
  }
  if (cs % 3 !== 0) throw new Error('Invalid corner twist');
  for (let i = 0; i < 12; i++) {
    const p = c.ep[i], o = c.eo[i];
    if (p > 11 || (em & (1 << p)) || o > 1) throw new Error('Invalid edge');
    em |= 1 << p;
    es ^= o;
  }
  if (es !== 0 || parity(c.cp, 8) !== parity(c.ep, 12)) throw new Error('Invalid parity');
}

function parseFacelets(str: string): Cubie {
  const s = str.trim();
  if (s.length !== 54) throw new Error('Invalid facelet length');
  const f = new Uint8Array(54);
  const cnt = new Uint8Array(6);
  for (let i = 0; i < 54; i++) {
    const idx = FACE_NAMES.indexOf(s[i]);
    if (idx < 0) throw new Error('Invalid facelet char');
    f[i] = idx;
    cnt[idx]++;
  }
  for (let c = 0; c < 6; c++) {
    if (cnt[c] !== 9 || f[c * 9 + 4] !== c) throw new Error('Invalid centers');
  }
  const cp = new Uint8Array(8).fill(9);
  const co = new Uint8Array(8);
  const ep = new Uint8Array(12).fill(15);
  const eo = new Uint8Array(12);
  for (let i = 0; i < 8; i++) {
    let o = 0;
    for (; o < 3; o++) {
      if (f[CF[i][o]] === 0 || f[CF[i][o]] === 3) break;
    }
    if (o > 2) throw new Error('Invalid corner orientation');
    const c0 = f[CF[i][o]], c1 = f[CF[i][(o + 1) % 3]], c2 = f[CF[i][(o + 2) % 3]];
    for (let j = 0; j < 8; j++) {
      if (c0 === CC[j][0] && c1 === CC[j][1] && c2 === CC[j][2]) {
        cp[i] = j;
        co[i] = o;
        break;
      }
    }
  }
  for (let i = 0; i < 12; i++) {
    const c0 = f[EF[i][0]], c1 = f[EF[i][1]];
    for (let j = 0; j < 12; j++) {
      if (c0 === EC[j][0] && c1 === EC[j][1]) {
        ep[i] = j;
        eo[i] = 0;
        break;
      }
      if (c0 === EC[j][1] && c1 === EC[j][0]) {
        ep[i] = j;
        eo[i] = 1;
        break;
      }
    }
  }
  const cube: Cubie = { cp, co, ep, eo };
  validateCube(cube);
  return cube;
}

function verifyMoves(cube: Cubie, moves: number[]): boolean {
  let cur: Cubie = {
    cp: new Uint8Array(cube.cp),
    co: new Uint8Array(cube.co),
    ep: new Uint8Array(cube.ep),
    eo: new Uint8Array(cube.eo),
  };
  for (const m of moves) cur = mulCubie(cur, MOVES[m]);
  for (let i = 0; i < 8; i++) if (cur.cp[i] !== i || cur.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (cur.ep[i] !== i || cur.eo[i] !== 0) return false;
  return true;
}

// Brotli-compressed WASM binary compiled from solver.c
const WASM_B64 = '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';

const wasmBytes = brotliDecompressSync(Buffer.from(WASM_B64, 'base64'));
const { instance } = await WebAssembly.instantiate(wasmBytes);
const exports = instance.exports as {
  initTables: () => void;
  solveBatch: (nCubes: number, budget: number) => number;
  getIoBuf: () => number;
  memory: WebAssembly.Memory;
};

exports.initTables();
const bufOff = exports.getIoBuf();
const mem = new Uint8Array(exports.memory.buffer);

const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(inputDir).sort();
const cubes = ids.map((id) => parseFacelets(readFileSync(join(inputDir, id, 'cube.txt'), 'utf8')));

const WORK_BUDGET = 105000000;
for (let start = 0; start < cubes.length; start += 16) {
  const count = Math.min(16, cubes.length - start);
  for (let k = 0; k < count; k++) {
    const c = cubes[start + k];
    const off = bufOff + k * 40;
    mem.set(c.cp, off);
    mem.set(c.co, off + 8);
    mem.set(c.ep, off + 16);
    mem.set(c.eo, off + 28);
  }
  const chunkBudget = Math.max(1000000, Math.floor((WORK_BUDGET * count) / cubes.length));
  exports.solveBatch(count, chunkBudget);
  for (let k = 0; k < count; k++) {
    const id = ids[start + k];
    const outOff = bufOff + k * 64;
    const len = mem[outOff];
    const moves = Array.from(mem.subarray(outOff + 1, outOff + 1 + len));
    if (!verifyMoves(cubes[start + k], moves)) {
      throw new Error(`Verification failed for ${id}`);
    }
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), moves.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
  }
}
