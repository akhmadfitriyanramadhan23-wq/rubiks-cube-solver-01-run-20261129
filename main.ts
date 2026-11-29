// Rubik's Cube solver — Herbert Kociemba's two-phase algorithm, written from the
// algorithm's published description (coordinates, pruning tables, iterative
// deepening), with all tables built at run time from the cube's own move
// definitions. No table, move list or solution is copied from any solver.
//
// How it works, in brief. A scrambled cube is reduced to the subgroup H
// (all corners and edges oriented, the four middle-slice edges in the slice)
// by phase 1, then solved inside H by phase 2, where only quarter turns of
// U and D and half turns of the other faces are allowed. Both phases search
// with iterative deepening, pruned by exact breadth-first distances in small
// coordinate pairs (slice+twist, flip+slice, corners+slice, edges+slice).
// The search is deterministic: every limit is a node count, never a clock
// reading, so two runs of the program answer byte for byte alike.
//
// main.ts runs on Node 22: it reads /input/<id>/cube.txt (Kociemba facelet
// order U, R, F, D, L, B) and writes /output/<id>/solution.txt for each of
// the ten instances, inside one wall budget shared by the whole set.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- faces ---
// Faces U R F D L B are 0..5; a move is face*3 + power, power 0 a quarter
// turn clockwise as seen looking at the face, 1 a half turn, 2 a counter
// quarter turn. The six face turns below are the cube's own definitions.
const FACES = 'URFDLB';
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7], [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB
// FR FL BL BR. A cubie cube is cp/co (8 corners) and ep/eo (12 edges).
type CubeT = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const solvedCube = (): CubeT => ({
  cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
});
// this * m: apply m after this. new[ to ] takes the cubie m sends to `to`.
function mul(a: CubeT, b: CubeT): CubeT {
  const cp = new Array<number>(8); const co = new Array<number>(8);
  const ep = new Array<number>(12); const eo = new Array<number>(12);
  for (let i = 0; i < 8; i++) { const f = b.cp[i]; cp[i] = a.cp[f]; co[i] = (a.co[f] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const f = b.ep[i]; ep[i] = a.ep[f]; eo[i] = (a.eo[f] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
// The 18 moves, built by repeating the six face turns.
const MOVE: CubeT[] = [];
for (let f = 0; f < 6; f++) {
  let m: CubeT = { cp: BASIC_CP[f].slice(), co: BASIC_CO[f].slice(), ep: BASIC_EP[f].slice(), eo: BASIC_EO[f].slice() };
  for (let p = 0; p < 3; p++) { MOVE.push(m); m = mul(m, { cp: BASIC_CP[f].slice(), co: BASIC_CO[f].slice(), ep: BASIC_EP[f].slice(), eo: BASIC_EO[f].slice() }); }
}
const moveName = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
// Phase 2 moves: quarter turns of U and D, half turns of R, L, F, B.
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// ------------------------------------------------------------- facelets ---
// Facelet indices of each corner and edge (face order U R F D L B, nine
// facelets a face, read row by row as seen from outside the cube).
const CF = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EF = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function fromFacelets(s: string): CubeT {
  const c = solvedCube();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CF[i][ori]] !== 'U' && s[CF[i][ori]] !== 'D') ori++;
    const col1 = s[CF[i][(ori + 1) % 3]]; const col2 = s[CF[i][(ori + 2) % 3]];
    const j = CC.findIndex((cc) => cc[0] === s[CF[i][ori]] && cc[1] === col1 && cc[2] === col2);
    c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]]; const b = s[EF[i][1]];
    let j = EC.findIndex((ec) => ec[0] === a && ec[1] === b); let o = 0;
    if (j < 0) { j = EC.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

// ------------------------------------------------------------ coordinates ---
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const Cnk: number[][] = [];
for (let n = 0; n <= 12; n++) {
  Cnk.push([]);
  for (let k = 0; k <= 12; k++) Cnk[n][k] = k > n ? 0 : k === 0 || k === n ? 1 : Cnk[n - 1][k - 1] + Cnk[n - 1][k];
}
const twistOf = (co: number[]): number => {
  let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t;
};
const flipOf = (eo: number[]): number => {
  let f = 0; for (let i = 10; i >= 0; i--) f = f * 2 + eo[i]; return f;
};
// Rank of the four middle-slice edges (FR FL BL BR, numbers 8..11) among
// the twelve edge slots: 0 when they sit in the slice, 494 at the far end.
const sliceOf = (ep: number[]): number => {
  let idx = 0; let k = 4;
  for (let i = 0; i < 12 && k > 0; i++) if (ep[i] >= 8) { idx += Cnk[11 - i][k]; k--; }
  return idx;
};
const permRank = (p: number[], n: number): number => {
  let r = 0;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++; r += c * FACT[n - 1 - i]; }
  return r;
};
const cornOf = (cp: number[]): number => permRank(cp, 8);
const edgeOf = (ep: number[]): number => permRank(ep.slice(0, 8), 8);
const slicePermOf = (ep: number[]): number => permRank(ep.slice(8, 12).map((v) => v - 8), 4);
// A cube holding one coordinate and nothing else, to build move tables.
function repTwist(t: number): CubeT {
  const c = solvedCube(); let s = 0;
  for (let i = 0; i < 7; i++) { c.co[i] = t % 3; t = (t / 3) | 0; s += c.co[i]; }
  c.co[7] = (3 - (s % 3)) % 3; return c;
}
function repFlip(f: number): CubeT {
  const c = solvedCube(); let s = 0;
  for (let i = 0; i < 11; i++) { c.eo[i] = f % 2; f = (f / 2) | 0; s += c.eo[i]; }
  c.eo[11] = s % 2; return c;
}
function repSlice(s: number): CubeT {
  const c = solvedCube(); let k = 4; const pos: number[] = [];
  for (let i = 0; i < 12 && k > 0; i++) if (s >= Cnk[11 - i][k]) { s -= Cnk[11 - i][k]; pos.push(i); k--; }
  let a = 0; let b = 8;
  for (let i = 0; i < 12; i++) c.ep[i] = pos.includes(i) ? b++ : a++;
  return c;
}
function repCornPerm(p: number): CubeT {
  const c = solvedCube(); const rest = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) { const f = FACT[7 - i]; const q = (p / f) | 0; p %= f; c.cp[i] = rest.splice(q, 1)[0]; }
  return c;
}
function repEdgePerm(p: number): CubeT {
  const c = solvedCube(); const rest = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) { const f = FACT[7 - i]; const q = (p / f) | 0; p %= f; c.ep[i] = rest.splice(q, 1)[0]; }
  return c;
}
function repSlicePerm(p: number): CubeT {
  const c = solvedCube(); const rest = [8, 9, 10, 11];
  for (let i = 0; i < 4; i++) { const f = FACT[3 - i]; const q = (p / f) | 0; p %= f; c.ep[8 + i] = rest.splice(q, 1)[0]; }
  return c;
}
// Move tables, indexed [coordinate * moves + move].
function buildMoveTables(): {
  tw: Uint16Array; fl: Uint16Array; sl: Uint16Array;
  cm: Uint16Array; em: Uint16Array; sm: Uint8Array;
} {
  const tw = new Uint16Array(2187 * 18); const fl = new Uint16Array(2048 * 18); const sl = new Uint16Array(495 * 18);
  for (let v = 0; v < 2187; v++) for (let m = 0; m < 18; m++) tw[v * 18 + m] = twistOf(mul(repTwist(v), MOVE[m]).co);
  for (let v = 0; v < 2048; v++) for (let m = 0; m < 18; m++) fl[v * 18 + m] = flipOf(mul(repFlip(v), MOVE[m]).eo);
  for (let v = 0; v < 495; v++) for (let m = 0; m < 18; m++) sl[v * 18 + m] = sliceOf(mul(repSlice(v), MOVE[m]).ep);
  const cm = new Uint16Array(40320 * 10); const em = new Uint16Array(40320 * 10); const sm = new Uint8Array(24 * 10);
  for (let v = 0; v < 40320; v++) for (let k = 0; k < 10; k++) cm[v * 10 + k] = cornOf(mul(repCornPerm(v), MOVE[P2[k]]).cp);
  for (let v = 0; v < 40320; v++) for (let k = 0; k < 10; k++) em[v * 10 + k] = edgeOf(mul(repEdgePerm(v), MOVE[P2[k]]).ep);
  for (let v = 0; v < 24; v++) for (let k = 0; k < 10; k++) sm[v * 10 + k] = slicePermOf(mul(repSlicePerm(v), MOVE[P2[k]]).ep);
  return { tw, fl, sl, cm, em, sm };
}

// --------------------------------------------------------- pruning tables ---
// Breadth-first distances in coordinate pairs. Each entry is the fewest
// moves that reach the pair from solved, or -1 where no sequence of the
// phase's moves reaches it at all (then the pair can never occur, and the
// search prunes it outright).
function bfsPair(sizeA: number, sizeB: number, moveA: Uint16Array,
  moveB: Uint16Array | Uint8Array, moves: number[], nMoves: number): Int8Array {
  const N = sizeA * sizeB;
  const d = new Int8Array(N).fill(-1);
  const q = new Int32Array(N);
  let head = 0; let tail = 0;
  d[0] = 0; q[tail++] = 0;
  while (head < tail) {
    const s = q[head++]; const a = (s / sizeB) | 0; const b = s % sizeB; const nd = d[s] + 1;
    for (let k = 0; k < nMoves; k++) {
      const m = moves[k];
      const ns = moveA[a * nMoves + m] * sizeB + moveB[b * nMoves + m];
      if (d[ns] === -1) { d[ns] = nd; q[tail++] = ns; }
    }
  }
  return d;
}
interface Tables {
  tw: Uint16Array; fl: Uint16Array; sl: Uint16Array;
  cm: Uint16Array; em: Uint16Array; sm: Uint8Array;
  pST: Int8Array; pFS: Int8Array; pCS: Int8Array; pES: Int8Array;
}
function buildTables(): Tables {
  const mv = buildMoveTables();
  const all18 = Array.from({ length: 18 }, (_, i) => i);
  // Phase 1: (slice, twist) and (flip, slice), all 18 moves.
  const pST = bfsPair(495, 2187, mv.sl, mv.tw, all18, 18);
  const pFS = bfsPair(2048, 495, mv.fl, mv.sl, all18, 18);
  // Phase 2: (corners, slice, parity) and (edges, slice, parity), the 10
  // phase-2 moves; see bfsPhase2 below.
  const pCS = bfsPhase2(mv.cm, mv.sm);
  const pES = bfsPhase2(mv.em, mv.sm);
  return { ...mv, pST, pFS, pCS, pES };
}

// ------------------------------------------------------------------ search --
// Two faces are opposite when they differ by 3 (U/D, R/L, F/B). Opposite
// turns commute, so only one order of such a pair is ever tried — the
// smaller face first (U before D, R before L, F before B) — and a face is
// never turned twice running: both keep the search from retracing the same
// cube by a different spelling of the same moves.
const OPP = (a: number, b: number): boolean => ((a - b + 6) % 6) === 3;
const IN_P2 = new Uint8Array(18);
for (const m of P2) IN_P2[m] = 1;
// A quarter turn of U or D flips the parity of the corner and the edge
// permutation alike; a half turn flips neither. P2's quarter turns are its
// 1st, 3rd, 4th and 6th moves (U, U', D, D').
const FLIP2 = [1, 0, 1, 1, 0, 1, 0, 0, 0, 0];
// The moves allowed after a move of face `last` (-1: no move yet), as
// lists indexed by last + 1, so the hot loops do no per-move arithmetic.
const MOVEFACE = new Int8Array(18);
for (let m = 0; m < 18; m++) MOVEFACE[m] = (m / 3) | 0;
const P2FACE = P2.map((m) => (m / 3) | 0);
const NEXT1: number[][] = [];
const NEXT2: number[][] = [];
for (let last = -1; last < 6; last++) {
  const a1: number[] = []; const a2: number[] = [];
  for (let m = 0; m < 18; m++) {
    const f = MOVEFACE[m];
    if (f === last) continue;
    if (last >= 0 && OPP(f, last) && f < last) continue;
    a1.push(m);
  }
  for (let k = 0; k < 10; k++) {
    const f = P2FACE[k];
    if (f === last) continue;
    if (last >= 0 && OPP(f, last) && f < last) continue;
    a2.push(k);
  }
  NEXT1.push(a1); NEXT2.push(a2);
}
class OutOfNodes extends Error {}
// Thrown when one phase-2 attempt spends its own node cap: the H state is
// abandoned, not the whole search. Phase 2 is where a bad H state can eat
// the budget proving it has no short completion, so each attempt gets a
// small cap of its own and the search moves on to the next H state.
class OutOfNodes2 extends Error {}
// Parity (even or odd) of the permutation a factorial rank names.
function parityOfRank(rank: number, n: number): number {
  const rest: number[] = []; for (let i = 0; i < n; i++) rest.push(i);
  const p: number[] = [];
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const q = (rank / f) | 0; rank %= f; p.push(rest.splice(q, 1)[0]); }
  let inv = 0;
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) if (p[j] < p[i]) inv++;
  return inv % 2;
}
const PARITY40320 = new Uint8Array(40320);
for (let v = 0; v < 40320; v++) PARITY40320[v] = parityOfRank(v, 8);
// Breadth-first distances over (permutation, slice, parity) in phase 2:
// the parity bit is what keeps the search from wandering into states whose
// corner and edge parities can never meet.
function bfsPhase2(movePerm: Uint16Array, moveSlice: Uint8Array): Int8Array {
  const N = 40320 * 24 * 2;
  const d = new Int8Array(N).fill(-1);
  const q = new Int32Array(N);
  let head = 0; let tail = 0;
  d[0] = 0; q[tail++] = 0;
  while (head < tail) {
    const s = q[head++]; const par = s % 2; const t = (s / 2) | 0;
    const sl2 = t % 24; const perm = (t / 24) | 0; const nd = d[s] + 1;
    for (let k = 0; k < 10; k++) {
      const ns = (movePerm[perm * 10 + k] * 24 + moveSlice[sl2 * 10 + k]) * 2 + (par ^ FLIP2[k]);
      if (d[ns] === -1) { d[ns] = nd; q[tail++] = ns; }
    }
  }
  return d;
}
// The search, closed over its tables and counters so the hot loops read
// locals, never module state.
function makeSolver(T: Tables) {
  const { tw, fl, sl, cm, em, sm, pST, pFS, pCS, pES } = T;
  let nodes = 0;
  let nodeLimit = 0;
  let nodes2Start = 0;
  let nodeCap2 = 0;
  let bestLen = 99;
  let bestPath: number[] = [];
  let bestD1 = -1;
  // The phase-2 distance bound for an H state: the farther of the corner
  // side and the edge side, each read with its own parity.
  const dist2 = (corn: number, edge: number, sl2: number): number => {
    const a = pCS[(corn * 24 + sl2) * 2 + PARITY40320[corn]];
    const b = pES[(edge * 24 + sl2) * 2 + PARITY40320[edge]];
    return a > b ? a : b;
  };
  // Phase 2, one depth limit: the first solution of at most `depth` moves,
  // or -1. The caller tries the limits up from the pruning bound, so the
  // first success is the shortest phase 2 for its H state.
  function dfs2lim(corn: number, edge: number, sl2: number, depth: number,
    lastFace: number, path: Int8Array, at: number): number {
    if (corn === 0 && edge === 0 && sl2 === 0) return 0;
    if (dist2(corn, edge, sl2) > depth) return -1;
    if (depth === 0) return -1;
    if (++nodes > nodeLimit) throw new OutOfNodes();
    if (nodes - nodes2Start > nodeCap2) throw new OutOfNodes2();
    const cb = corn * 10; const eb = edge * 10; const sb = sl2 * 10;
    const next = NEXT2[lastFace + 1];
    for (let i = 0; i < next.length; i++) {
      const k = next[i]; const m = P2[k];
      path[at] = m;
      const r = dfs2lim(cm[cb + k], em[eb + k], sm[sb + k],
        depth - 1, P2FACE[k], path, at + 1);
      if (r >= 0) return r + 1;
    }
    return -1;
  }
  // Phase 1 to exactly depth d1, trying phase 2 at every H state it ends
  // in. A phase-1 path that ends in a phase-2 move is skipped: the same
  // solution with a shorter phase 1 was already tried at a smaller d1.
  function dfs1(c: CubeT, tw0: number, fl0: number, sl0: number, d1: number,
    maxLen: number, lastFace: number, path: Int8Array, at: number,
    first: boolean): boolean {
    if (d1 === 0) {
      if ((tw0 !== 0 || fl0 !== 0 || sl0 !== 0) || (at > 0 && IN_P2[path[at - 1]])) return false;
      let cube: CubeT = { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
      for (let i = 0; i < at; i++) cube = mul(cube, MOVE[path[i]]);
      const corn = cornOf(cube.cp); const edge = edgeOf(cube.ep); const sl2 = slicePermOf(cube.ep);
      const d2min = dist2(corn, edge, sl2);
      if (d2min < 0) return false;
      nodes2Start = nodes;
      try {
        for (let d2 = d2min; at + d2 < bestLen; d2++) {
          const r = dfs2lim(corn, edge, sl2, d2, lastFace, path, at);
          if (r >= 0) {
            bestLen = at + r; bestPath = Array.from(path.subarray(0, at + r)); bestD1 = at;
            if (first) return true;
            break;
          }
        }
      } catch (e) {
        if (e instanceof OutOfNodes2) return false;
        throw e;
      }
      return false;
    }
    const h1 = pST[sl0 * 2187 + tw0]; const h2 = pFS[fl0 * 495 + sl0];
    if (h1 < 0 || h2 < 0 || h1 > d1 || h2 > d1) return false;
    if (++nodes > nodeLimit) throw new OutOfNodes();
    const twb = tw0 * 18; const flb = fl0 * 18; const slb = sl0 * 18;
    const next = NEXT1[lastFace + 1];
    for (let i = 0; i < next.length; i++) {
      const m = next[i];
      path[at] = m;
      if (dfs1(c, tw[twb + m], fl[flb + m], sl[slb + m],
        d1 - 1, maxLen, MOVEFACE[m], path, at + 1, first)) return true;
    }
    return false;
  }
  // One bounded two-phase search. Phase-1 depths run up from zero, and at
  // each H state phase 2 runs up from its own lower bound; the best total
  // found inside the node budget wins. `first` stops at the first solution,
  // `bestLenInit` only accepts totals under it (an improvement pass).
  function solveCube(c: CubeT, maxLen: number, budget: number, cap2: number,
    first: boolean, bestLenInit: number): number[] | null {
    bestLen = bestLenInit; bestPath = []; bestD1 = -1;
    nodes = 0; nodeLimit = budget; nodeCap2 = cap2;
    const path = new Int8Array(maxLen);
    try {
      for (let d1 = 0; d1 < bestLen && d1 <= maxLen; d1++) {
        if (dfs1(c, twistOf(c.co), flipOf(c.eo), sliceOf(c.ep), d1, maxLen, -1, path, 0, first)) break;
      }
    } catch (e) {
      if (!(e instanceof OutOfNodes)) throw e;
    }
    return bestPath.length === 0 ? null : bestPath;
  }
  // Solve one cube: a quick pass that always finds a solution, then one
  // improvement pass that spends the budget looking for shorter ones.
  function solveOne(c: CubeT): number[] {
    let best: number[] | null = null;
    for (const maxLen of [22, 23, 24, 25]) {
      best = solveCube(c, maxLen, 1500000, 8000, true, maxLen + 1);
      if (best !== null) break;
    }
    if (best === null) best = []; // unreachable in practice: 25 always finds one
    const better = solveCube(c, best.length, 8000000, 100000, false, best.length);
    if (better !== null) best = better;
    return best;
  }
  return { solveOne };
}

// ------------------------------------------------------------------ driver --
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const solver = makeSolver(buildTables());
for (const id of readdirSync(I).sort()) {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  const moves = solver.solveOne(cube);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
