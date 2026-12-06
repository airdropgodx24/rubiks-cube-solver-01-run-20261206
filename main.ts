// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261206.
//
// Implements Herbert Kociemba's two-phase algorithm (the published method: phase 1 into the
// subgroup <U, D, R2, F2, L2, B2>, phase 2 inside it), written fresh for this entry. The cubie
// move tables are derived here from 3D geometry (each sticker is a position + normal vector;
// a face turn is a 90-degree rotation of one layer), and every coordinate / move / pruning
// table is generated at startup. Search budgets are counted in nodes, never by the clock, so
// two runs on the same input produce byte-identical output.
//
// Reads  <input>/<id>/cube.txt   (54-letter facelet string, faces U R F D L B)
// Writes <output>/<id>/solution.txt (space-separated half-turn-metric moves)
// Input/output roots default to /input and /output; MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR
// override them for local testing.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const FACES = 'URFDLB';
const SOLVED = 'UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB';

// ------------------------------------------------------------------ 3D geometry
// Axes: x toward R, y toward U, z toward F. A sticker is a surface position (each
// coordinate in -1..1, at least one at +-1) plus the outward normal of its face.
// Facelet index = face*9 + row*3 + col, faces U R F D L B, each face read row by row
// as seen from outside (U up for the side faces, F at the bottom of U's picture and
// at the top of D's picture) -- Kociemba's facelet order.
function stickerGeom(face, r, c) {
  switch (face) {
    case 0: return [[c - 1, 1, r - 1], [0, 1, 0]];    // U
    case 1: return [[1, 1 - r, 1 - c], [1, 0, 0]];    // R
    case 2: return [[c - 1, 1 - r, 1], [0, 0, 1]];    // F
    case 3: return [[c - 1, -1, 1 - r], [0, -1, 0]];  // D
    case 4: return [[-1, 1 - r, c - 1], [-1, 0, 0]];  // L
    default: return [[1 - c, 1 - r, -1], [0, 0, -1]]; // B
  }
}
const FACELET_POS = [];
const FACELET_NRM = [];
const FACELET_INDEX = new Map();
for (let f = 0; f < 6; f++) {
  for (let r = 0; r < 3; r++) {
    for (let c = 0; c < 3; c++) {
      const [p, n] = stickerGeom(f, r, c);
      const idx = f * 9 + r * 3 + c;
      FACELET_POS[idx] = p;
      FACELET_NRM[idx] = n;
      FACELET_INDEX.set(p.join(',') + '|' + n.join(','), idx);
    }
  }
}
const faceletIndex = (p, n) => FACELET_INDEX.get(p.join(',') + '|' + n.join(','));
function faceOfNormal(n) {
  if (n[1] === 1) return 0;
  if (n[0] === 1) return 1;
  if (n[2] === 1) return 2;
  if (n[1] === -1) return 3;
  if (n[0] === -1) return 4;
  return 5;
}
const FACE_NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];

// A clockwise quarter turn of a face, as a rotation of vectors (positions and normals).
function rotVec(face, v) {
  const [x, y, z] = v;
  switch (face) {
    case 0: return [-z, y, x];   // U
    case 1: return [x, z, -y];   // R
    case 2: return [y, -x, z];   // F
    case 3: return [z, y, -x];   // D
    case 4: return [x, -z, y];   // L
    default: return [-y, x, z];  // B
  }
}
function inLayer(face, p) {
  switch (face) {
    case 0: return p[1] === 1;
    case 1: return p[0] === 1;
    case 2: return p[2] === 1;
    case 3: return p[1] === -1;
    case 4: return p[0] === -1;
    default: return p[2] === -1;
  }
}

// ------------------------------------------------------------------ cubies
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
const CORNER_POS = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
const EDGE_POS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];
const posKey = (p) => p.join(',');
const CORNER_AT = new Map(CORNER_POS.map((p, i) => [posKey(p), i]));
const EDGE_AT = new Map(EDGE_POS.map((p, i) => [posKey(p), i]));

const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];

// Sticker slots of a cubie position, as outward normals. Slot 0 is the reference face
// (U/D for corners and UD edges, F/B for slice edges); corner slots 1,2 follow in
// clockwise order as seen from outside the corner, so orientation adds mod 3 under turns.
function cornerSlots(p) {
  const n0 = [0, Math.sign(p[1]), 0];
  const nx = [Math.sign(p[0]), 0, 0];
  const nz = [0, 0, Math.sign(p[2])];
  const into = [-p[0], -p[1], -p[2]];
  return dot(cross(n0, nx), into) > 0 ? [n0, nx, nz] : [n0, nz, nx];
}
function edgeSlots(p) {
  if (p[1] !== 0) return [[0, Math.sign(p[1]), 0], p[0] !== 0 ? [Math.sign(p[0]), 0, 0] : [0, 0, Math.sign(p[2])]];
  return [[0, 0, Math.sign(p[2])], [Math.sign(p[0]), 0, 0]];
}
const CORNER_SLOTS = CORNER_POS.map(cornerSlots);
const EDGE_SLOTS = EDGE_POS.map(edgeSlots);
const CORNER_FACELET = CORNER_POS.map((p, i) => CORNER_SLOTS[i].map((n) => faceletIndex(p, n)));
const EDGE_FACELET = EDGE_POS.map((p, i) => EDGE_SLOTS[i].map((n) => faceletIndex(p, n)));
// Colour (face letter) of the sticker in home slot s of cubie j.
const CORNER_HOME = CORNER_SLOTS.map((slots) => slots.map((n) => FACES[faceOfNormal(n)]));
const EDGE_HOME = EDGE_SLOTS.map((slots) => slots.map((n) => FACES[faceOfNormal(n)]));

// Cube state: cp/co (cubie at each corner position + orientation 0..2),
// ep/eo (cubie at each edge position + orientation 0..1).
function solvedState() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneState(st) {
  return { cp: st.cp.slice(), co: st.co.slice(), ep: st.ep.slice(), eo: st.eo.slice() };
}
function isSolved(st) {
  for (let i = 0; i < 8; i++) if (st.cp[i] !== i || st.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (st.ep[i] !== i || st.eo[i] !== 0) return false;
  return true;
}

// The six quarter turns as cubie permutations, derived from the 3D rotations above:
// for each destination position, which source position its cubie comes from, and the
// orientation delta the arriving cubie picks up.
const BASIC = [];
for (let f = 0; f < 6; f++) {
  const cpSrc = new Int8Array(8);
  const coDelta = new Int8Array(8);
  const epSrc = new Int8Array(12);
  const eoDelta = new Int8Array(12);
  for (let i = 0; i < 8; i++) {
    const p = CORNER_POS[i];
    if (!inLayer(f, p)) { cpSrc[i] = i; continue; }
    const dest = CORNER_AT.get(posKey(rotVec(f, p)));
    cpSrc[dest] = i;
    const n0r = rotVec(f, CORNER_SLOTS[i][0]);
    coDelta[dest] = CORNER_SLOTS[dest].findIndex((n) => n[0] === n0r[0] && n[1] === n0r[1] && n[2] === n0r[2]);
  }
  for (let i = 0; i < 12; i++) {
    const p = EDGE_POS[i];
    if (!inLayer(f, p)) { epSrc[i] = i; continue; }
    const dest = EDGE_AT.get(posKey(rotVec(f, p)));
    epSrc[dest] = i;
    const n0r = rotVec(f, EDGE_SLOTS[i][0]);
    const s0 = EDGE_SLOTS[dest][0];
    eoDelta[dest] = (n0r[0] === s0[0] && n0r[1] === s0[1] && n0r[2] === s0[2]) ? 0 : 1;
  }
  BASIC.push({ cpSrc, coDelta, epSrc, eoDelta });
}

function applyBasic(st, f) {
  const mv = BASIC[f];
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let d = 0; d < 8; d++) { const s = mv.cpSrc[d]; cp[d] = st.cp[s]; co[d] = (st.co[s] + mv.coDelta[d]) % 3; }
  for (let d = 0; d < 12; d++) { const s = mv.epSrc[d]; ep[d] = st.ep[s]; eo[d] = (st.eo[s] + mv.eoDelta[d]) & 1; }
  return { cp, co, ep, eo };
}
// Move number m = face*3 + power (power 0: quarter, 1: half, 2: counter-quarter).
function applyMove(st, m) {
  const f = (m / 3) | 0;
  let out = st;
  for (let k = 0; k <= m % 3; k++) out = applyBasic(out, f);
  return out;
}
function applyMoves(st, moves) {
  let out = st;
  for (const m of moves) out = applyMove(out, m);
  return out;
}

// ------------------------------------------------------------------ facelets <-> cubies
function parseFacelets(s) {
  if (typeof s !== 'string' || s.length !== 54) return null;
  const st = solvedState();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    const cols = CORNER_FACELET[i].map((fi) => s[fi]);
    const ori = cols.findIndex((ch) => ch === 'U' || ch === 'D');
    if (ori < 0) return null;
    const key = cols.slice().sort().join('');
    let j = -1;
    for (let k = 0; k < 8; k++) if (CORNER_HOME[k].slice().sort().join('') === key) { j = k; break; }
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    st.cp[i] = j;
    st.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const c0 = s[EDGE_FACELET[i][0]];
    const c1 = s[EDGE_FACELET[i][1]];
    let j = -1;
    for (let k = 0; k < 12; k++) {
      const h = EDGE_HOME[k];
      if ((h[0] === c0 && h[1] === c1) || (h[0] === c1 && h[1] === c0)) { j = k; break; }
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    st.ep[i] = j;
    st.eo[i] = c0 === EDGE_HOME[j][0] ? 0 : 1;
  }
  return toFacelets(st) === s ? st : null;
}
function toFacelets(st) {
  const out = new Array(54);
  for (let f = 0; f < 6; f++) out[9 * f + 4] = FACES[f];
  for (let i = 0; i < 8; i++) {
    const j = st.cp[i];
    const o = st.co[i];
    for (let k = 0; k < 3; k++) out[CORNER_FACELET[i][k]] = CORNER_HOME[j][(k - o + 3) % 3];
  }
  for (let i = 0; i < 12; i++) {
    const j = st.ep[i];
    const o = st.eo[i];
    for (let k = 0; k < 2; k++) out[EDGE_FACELET[i][k]] = EDGE_HOME[j][(k - o + 2) % 2];
  }
  return out.join('');
}

// Inverse cube: the state reached by undoing the scramble.
function invertState(st) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[st.cp[i]] = i; co[st.cp[i]] = (3 - st.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[st.ep[i]] = i; eo[st.ep[i]] = st.eo[i]; }
  return { cp, co, ep, eo };
}
// A solution of the inverse cube, read backwards with every move inverted, solves the cube.
function uninvertMoves(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i];
    out.push(((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3)));
  }
  return out;
}

// Whole-cube rotation views, as conjugation: the view of a cube under rotation R is the
// same physical cube with sticker positions rotated by R and colours renamed by R (the
// colour of face f becomes the colour of the face R carries f to). Centres stay normal,
// so the view is an ordinary cubie state; a solution of the view maps back move by move
// through the inverse face renaming. Each entry is [R, R-inverse].
const ROTATIONS = [
  [(v) => v, (v) => v],                                  // identity
  [([x, y, z]) => [x, -z, y], ([x, y, z]) => [x, z, -y]], // about x: U axis -> F axis
  [([x, y, z]) => [y, -x, z], ([x, y, z]) => [-y, x, z]], // about z: U axis -> R axis
];
function rotateState(st, rot) {
  const [R, Rinv] = rot;
  const s = toFacelets(st);
  const colorMap = {};
  for (let f = 0; f < 6; f++) colorMap[FACES[f]] = FACES[faceOfNormal(R(FACE_NORMAL[f]))];
  const out = new Array(54);
  for (let i = 0; i < 54; i++) {
    out[i] = colorMap[s[faceletIndex(Rinv(FACELET_POS[i]), Rinv(FACELET_NRM[i]))]];
  }
  return parseFacelets(out.join(''));
}
// Move-face map for a rotation view: a turn of face f' in the view is the turn of face
// f on the original, where R carries f's normal to f's normal. Indexed by f'.
function rotationFaceMap(rot) {
  const R = rot[0];
  const map = new Array(6);
  for (let f = 0; f < 6; f++) map[faceOfNormal(R(FACE_NORMAL[f]))] = f;
  return map;
}
function unrotateMoves(moves, faceMap) {
  return moves.map((m) => faceMap[(m / 3) | 0] * 3 + (m % 3));
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ------------------------------------------------------------------ coordinates
// Phase 1 coordinates: twist (corner orientations, 3^7), flip (edge orientations, 2^11),
// slice (which 4 of the 12 edge positions hold the slice edges FR FL BL BR, C(12,4)=495)
// together with their permutation (24) as one coordinate of 11880.
// Phase 2 coordinates: cornerPerm (8! ), udEdgePerm (permutation of the 8 UD edges, 8!),
// slicePerm (4!). All tables below are generated at startup from the cubie model.
function cnk(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
// Rank of a permutation of 0..n-1 (Lehmer code).
function permRank(a) {
  const n = a.length;
  let rank = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) smaller++;
    rank += smaller * FACT[n - 1 - i];
  }
  return rank;
}
function permUnrank(rank, n) {
  const pool = [];
  for (let i = 0; i < n; i++) pool.push(i);
  const out = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const k = Math.floor(rank / f);
    rank -= k * f;
    out[i] = pool.splice(k, 1)[0];
  }
  return out;
}
// Combination rank of the positions (ascending p[0..k-1] out of n), counted from the end
// so the solved slice placement ranks 0: rank = sum_t C(n-1-p[k-1-t], t+1).
function comboRank(pos, n) {
  const k = pos.length;
  let rank = 0;
  for (let t = 0; t < k; t++) rank += cnk(n - 1 - pos[k - 1 - t], t + 1);
  return rank;
}
function comboUnrank(rank, n, k) {
  const q = new Array(k);
  let rest = rank;
  for (let t = k - 1; t >= 0; t--) {
    let v = t;
    while (cnk(v + 1, t + 1) <= rest) v++;
    q[t] = v;
    rest -= cnk(v, t + 1);
  }
  const pos = new Array(k);
  for (let t = 0; t < k; t++) pos[t] = n - 1 - q[k - 1 - t];
  return pos;
}

const getTwist = (st) => { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + st.co[i]; return v; };
function setTwist(st, v) {
  let sum = 0;
  for (let i = 6; i >= 0; i--) { st.co[i] = v % 3; sum += st.co[i]; v = (v / 3) | 0; }
  st.co[7] = (3 - (sum % 3)) % 3;
}
const getFlip = (st) => { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + st.eo[i]; return v; };
function setFlip(st, v) {
  let sum = 0;
  for (let i = 10; i >= 0; i--) { st.eo[i] = v & 1; sum += st.eo[i]; v >>= 1; }
  st.eo[11] = sum & 1;
}
// Slice coordinate: combo*24 + perm of cubies 8..11 in ascending position order.
function getSlice(st) {
  const pos = [];
  const cub = [];
  for (let i = 0; i < 12; i++) if (st.ep[i] >= 8) { pos.push(i); cub.push(st.ep[i] - 8); }
  return comboRank(pos, 12) * 24 + permRank(cub);
}
function setSlice(st, v) {
  const perm = permUnrank(v % 24, 4);
  const pos = comboUnrank((v / 24) | 0, 12, 4);
  for (let i = 0; i < 12; i++) st.ep[i] = -1;
  for (let t = 0; t < 4; t++) st.ep[pos[t]] = perm[t] + 8;
}
const getCornerPerm = (st) => permRank(st.cp);
const getUdEdgePerm = (st) => permRank(st.ep.slice(0, 8));

// ------------------------------------------------------------------ tables
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 11880;
const N_COMBO = 495;
const N_PERM8 = 40320;
// Phase 2 moves: U U2 U' R2 F2 D D2 D' L2 B2 (move numbers).
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
// Moves allowed after a move of face `last` (6 = none yet): never the same face twice,
// and of two opposite faces only the later one in U<D, R<L, F<B order may follow.
function nextMoves(last, phase2Only) {
  const out = [];
  const pool = phase2Only ? MOVES2 : Array.from({ length: 18 }, (_, m) => m);
  for (const m of pool) {
    const f = (m / 3) | 0;
    if (last === 6 || (f !== last && !(f === (last + 3) % 6 && f < last))) out.push(m);
  }
  return Int8Array.from(out);
}
const NEXT1 = Array.from({ length: 7 }, (_, last) => nextMoves(last, false));
const NEXT2 = Array.from({ length: 7 }, (_, last) => nextMoves(last, true));

let T = null;
function buildMoveTable(size, set, get, moves) {
  const table = new Int32Array(size * 18);
  const st = solvedState();
  for (let i = 0; i < size; i++) {
    set(st, i);
    const base = cloneState(st);
    for (const m of moves) table[i * 18 + m] = get(applyMove(cloneState(base), m));
  }
  return table;
}
function buildPruning(size, moves, next) {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const cur = queue[head++];
    const d = table[cur] + 1;
    for (const m of moves) {
      const nxt = next(cur, m);
      if (table[nxt] === 255) { table[nxt] = d; queue[tail++] = nxt; }
    }
  }
  return table;
}
function initTables() {
  if (T) return T;
  const all = Array.from({ length: 18 }, (_, m) => m);
  const twistMove = buildMoveTable(N_TWIST, (st, v) => setTwist(st, v), getTwist, all);
  const flipMove = buildMoveTable(N_FLIP, (st, v) => setFlip(st, v), getFlip, all);
  const sliceMove = buildMoveTable(N_SLICE, (st, v) => setSlice(st, v), getSlice, all);
  const cornerMove = buildMoveTable(N_PERM8, (st, v) => { st.cp = permUnrank(v, 8); }, getCornerPerm, MOVES2);
  const udEdgeMove = buildMoveTable(N_PERM8, (st, v) => { const p = permUnrank(v, 8); for (let i = 0; i < 8; i++) st.ep[i] = p[i]; }, getUdEdgePerm, MOVES2);
  const comboOf = (sliceCoord) => (sliceCoord / 24) | 0;
  const sliceTwistPrune = buildPruning(N_TWIST * N_COMBO, all, (i, m) => {
    const twist = (i / N_COMBO) | 0;
    const combo = i % N_COMBO;
    return twistMove[twist * 18 + m] * N_COMBO + comboOf(sliceMove[combo * 24 * 18 + m]);
  });
  const sliceFlipPrune = buildPruning(N_FLIP * N_COMBO, all, (i, m) => {
    const flip = (i / N_COMBO) | 0;
    const combo = i % N_COMBO;
    return flipMove[flip * 18 + m] * N_COMBO + comboOf(sliceMove[combo * 24 * 18 + m]);
  });
  const cornerSlicePrune = buildPruning(N_PERM8 * 24, MOVES2, (i, m) => {
    const cp = (i / 24) | 0;
    const sp = i % 24;
    return cornerMove[cp * 18 + m] * 24 + (sliceMove[sp * 18 + m] % 24);
  });
  const udEdgeSlicePrune = buildPruning(N_PERM8 * 24, MOVES2, (i, m) => {
    const ep = (i / 24) | 0;
    const sp = i % 24;
    return udEdgeMove[ep * 18 + m] * 24 + (sliceMove[sp * 18 + m] % 24);
  });
  T = { twistMove, flipMove, sliceMove, cornerMove, udEdgeMove, sliceTwistPrune, sliceFlipPrune, cornerSlicePrune, udEdgeSlicePrune };
  return T;
}

// ------------------------------------------------------------------ search
// Two-phase IDA*: phase 1 (iterative deepening on twist/flip/slice) reaches the subgroup,
// then phase 2 (cornerPerm/udEdgePerm/slicePerm) finishes inside it. `budget` counts search
// nodes (phase-1 + phase-2 recursive calls); when it runs out the search stops and returns
// the best complete solution found so far (null if none yet). With `firstOnly`, returns at
// the first complete solution. Only solutions strictly shorter than `maxLen + 1` are kept,
// i.e. callers pass maxLen = (current best length - 1) to search for an improvement.
function search(st, maxLen, budget, firstOnly) {
  initTables();
  const flip0 = getFlip(st);
  const twist0 = getTwist(st);
  const slice0 = getSlice(st);
  const combo0 = (slice0 / 24) | 0;
  const dist1 = (flip, twist, combo) => Math.max(T.sliceFlipPrune[flip * N_COMBO + combo], T.sliceTwistPrune[twist * N_COMBO + combo]);
  const dist2 = (cp, ep, sp) => Math.max(T.cornerSlicePrune[cp * 24 + sp], T.udEdgeSlicePrune[ep * 24 + sp]);

  const path = new Int8Array(64);
  let best = null;
  let bestLen = maxLen + 1;
  let spent = 0;
  let stop = false;

  function phase2(depth, togo, cp, ep, sp, last) {
    if (++spent > budget) { stop = true; return false; }
    if (togo === 0) return dist2(cp, ep, sp) === 0;
    if (dist2(cp, ep, sp) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, T.cornerMove[cp * 18 + m], T.udEdgeMove[ep * 18 + m], T.sliceMove[sp * 18 + m] % 24, (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let mid = st;
    for (let i = 0; i < d1; i++) mid = applyMove(mid, path[i]);
    const cp = getCornerPerm(mid);
    const ep = getUdEdgePerm(mid);
    const sp = getSlice(mid) % 24;
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(cp, ep, sp);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, cp, ep, sp, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (firstOnly) stop = true;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, combo, last) {
    if (++spent > budget) { stop = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, combo) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, combo) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, T.flipMove[flip * 18 + m], T.twistMove[twist * 18 + m], (T.sliceMove[combo * 24 * 18 + m] / 24) | 0, (m / 3) | 0);
      if (stop) return;
    }
  }

  const d1min = dist1(flip0, twist0, combo0);
  for (let d1 = d1min; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, combo0, 6);
  return { moves: best, nodes: spent };
}

// Merge neighbouring turns of one face (a safety pass; the search already avoids them
// inside each phase, but a phase boundary or a view change can create a pair).
function simplify(moves) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0;
    const p = (m % 3) + 1; // quarter turns: 1, 2 or 3
    if (out.length > 0 && ((out[out.length - 1] / 3) | 0) === f) {
      const q = ((out[out.length - 1] % 3) + 1 + p) % 4;
      out.pop();
      if (q !== 0) out.push(f * 3 + (q - 1));
    } else {
      out.push(m);
    }
  }
  return out;
}

// One view of the cube: a transformed state to solve, and the map taking a solution of
// the transformed state back to a solution of the original.
function makeViews(st) {
  const views = [];
  views.push({ state: st, back: (mv) => mv });
  views.push({ state: invertState(st), back: (mv) => uninvertMoves(mv) });
  for (let r = 1; r < ROTATIONS.length; r++) {
    const R = ROTATIONS[r];
    const rotated = rotateState(st, R);
    const faceMap = rotationFaceMap(R);
    views.push({ state: rotated, back: (mv) => unrotateMoves(mv, faceMap) });
    views.push({ state: invertState(rotated), back: (mv) => unrotateMoves(uninvertMoves(mv), faceMap) });
  }
  return views;
}

// Solve one cube: a guaranteed first solution, then budgeted improvement over several
// views. All budgets are node counts. `plan` = {first, round, extra, extraCap}.
function solveCube(st, plan) {
  if (isSolved(st)) return { moves: [], improve: () => 0 };
  let best = null;
  // Pass 1: first solution, plain view, widening length cap until one lands.
  for (const cap of [22, 26, 30]) {
    const r = search(st, cap, plan.first, true);
    if (r.moves) { best = simplify(r.moves); break; }
  }
  if (!best) return null;
  const views = makeViews(st);
  const improve = (budget) => {
    let spent = 0;
    for (const v of views) {
      if (best.length <= 1) break;
      const r = search(v.state, best.length - 1, budget, false);
      spent += r.nodes;
      if (r.moves) {
        const cand = simplify(v.back(r.moves));
        if (cand.length < best.length) best = cand;
      }
    }
    return spent;
  };
  improve(plan.round);
  return { get moves() { return best; }, improve };
}

function main() {
  const inDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  initTables();
  const ids = readdirSync(inDir).sort();
  const cubes = [];
  for (const id of ids) {
    let st = null;
    try {
      st = parseFacelets(readFileSync(join(inDir, id, 'cube.txt'), 'utf8').trim());
    } catch {
      st = null;
    }
    cubes.push({ id, st, result: null });
  }
  // Budgets (nodes, calibrated on the practice set at ~21M nodes/s on the build VM):
  // first solution per cube, one 6-view improvement round, then a capped extra round
  // for the cubes still at 20+ moves, longest first. Worst-case total work is bounded
  // by these constants, never by the clock.
  const plan = { first: 4000000, round: 3500000, extra: 10000000, extraCap: 120000000 };
  for (const c of cubes) {
    if (c.st) {
      try { c.result = solveCube(c.st, plan); } catch { c.result = null; }
    }
  }
  let allowance = plan.extraCap;
  const order = cubes
    .map((c, i) => ({ c, i, len: c.result ? c.result.moves.length : -1 }))
    .filter((x) => x.len >= 20)
    .sort((a, b) => (b.len - a.len) || (a.i - b.i));
  for (const x of order) {
    if (allowance <= 0) break;
    const per = Math.min(plan.extra, Math.floor(allowance / 6));
    if (per <= 0) break;
    try { allowance -= x.c.result.improve(per); } catch { /* keep current best */ }
  }
  for (const c of cubes) {
    mkdirSync(join(outDir, c.id), { recursive: true });
    const moves = c.result ? c.result.moves : [];
    writeFileSync(join(outDir, c.id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  }
}

const isMain = process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href;
if (isMain) main();

export { parseFacelets, toFacelets, applyMoves, isSolved, invertState, uninvertMoves, rotateState, rotationFaceMap, unrotateMoves, ROTATIONS, initTables, search, solveCube, simplify, moveName, solvedState, applyMove, getSlice, getTwist, getFlip, getCornerPerm, getUdEdgePerm, SOLVED };
