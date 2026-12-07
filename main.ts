// Rubik's cube solver for make.fun rubiks-cube-solver-01-run-20261206 (v2).
// Kociemba two-phase search budgeted by node counts only (never wall clock):
// a fast first solution is always held before improvement search spends its
// node budget looking for shorter ones. Improvement runs a combined
// phase-1/phase-2 depth-bounded search (target length L, phase-2 lower-bound
// pruning at every G1 entry) across 12 conjugation variants (6 choices of
// up-face x {cube, inverse}), allocating budget rounds to the cubes with the
// largest expected score gain. Deterministic: no clock or random reads.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
// Corner positions: URF UFL ULB UBR DFR DLF DBL DRB. Edge positions:
// UR UF UL UB DR DF DL DB FR FL BL BR. Facelet order U R F D L B, 9 each.
const CF = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const EF = [[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const CCOL = ['URF','UFL','ULB','UBR','DFR','DLF','DBL','DRB'];
const ECOL = ['UR','UF','UL','UB','DR','DF','DL','DB','FR','FL','BL','BR'];
// Quarter turns U R F D L B as cubie permutations/orientations (cube geometry).
const BASIC = [
  { cp:[3,0,1,2,4,5,6,7], co:[0,0,0,0,0,0,0,0], ep:[3,0,1,2,4,5,6,7,8,9,10,11], eo:[0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp:[4,1,2,0,7,5,6,3], co:[2,0,0,1,1,0,0,2], ep:[8,1,2,3,11,5,6,7,4,9,10,0], eo:[0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp:[1,5,2,3,0,4,6,7], co:[1,2,0,0,2,1,0,0], ep:[0,9,2,3,4,8,6,7,1,5,10,11], eo:[0,1,0,0,0,1,0,0,1,1,0,0] },
  { cp:[0,1,2,3,5,6,7,4], co:[0,0,0,0,0,0,0,0], ep:[0,1,2,3,5,6,7,4,8,9,10,11], eo:[0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp:[0,2,6,3,4,1,5,7], co:[0,1,2,0,0,2,1,0], ep:[0,1,10,3,4,5,9,7,8,2,6,11], eo:[0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp:[0,1,3,7,4,5,2,6], co:[0,0,1,2,0,0,2,1], ep:[0,1,2,11,4,5,6,10,8,9,3,7], eo:[0,0,0,1,0,0,0,1,0,0,1,1] },
];

function newCube() {
  return { cp:[0,1,2,3,4,5,6,7], co:[0,0,0,0,0,0,0,0], ep:[0,1,2,3,4,5,6,7,8,9,10,11], eo:[0,0,0,0,0,0,0,0,0,0,0,0] };
}
function mul(a, b) { // apply b to a
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
function invCube(a) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[a.cp[i]] = i; co[a.cp[i]] = (3 - a.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[a.ep[i]] = i; eo[a.ep[i]] = a.eo[i]; }
  return { cp, co, ep, eo };
}
function isSolvedCubie(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function parseFacelets(s) {
  const c = newCube();
  for (let i = 0; i < 8; i++) {
    const f = CF[i], cols = [s[f[0]], s[f[1]], s[f[2]]];
    let ori = 0;
    for (let k = 0; k < 3; k++) if (cols[k] === 'U' || cols[k] === 'D') ori = k;
    const key = cols[ori] + cols[(ori + 1) % 3] + cols[(ori + 2) % 3];
    c.cp[i] = CCOL.indexOf(key); c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const f = EF[i], cols = [s[f[0]], s[f[1]]];
    let idx = ECOL.indexOf(cols[0] + cols[1]);
    if (idx >= 0) { c.ep[i] = idx; c.eo[i] = 0; }
    else { c.ep[i] = ECOL.indexOf(cols[1] + cols[0]); c.eo[i] = 1; }
  }
  return c;
}

// Move cubies: index = face*3 + power (0 = quarter CW, 1 = half, 2 = CCW).
const MOVES = [];
for (let f = 0; f < 6; f++) {
  MOVES.push(BASIC[f]);
  MOVES.push(mul(BASIC[f], BASIC[f]));
  MOVES.push(mul(mul(BASIC[f], BASIC[f]), BASIC[f]));
}
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U U2 U' D D2 D' R2 F2 L2 B2

function applyMoves(c, moves) {
  let r = c;
  for (const m of moves) r = mul(r, MOVES[m]);
  return r;
}
function moveName(m) {
  const p = m % 3;
  return FACES[(m / 3) | 0] + (p === 1 ? '2' : p === 2 ? "'" : '');
}
function invertMoves(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i], p = m % 3;
    out.push(m - p + (p === 1 ? 1 : 2 - p));
  }
  return out;
}

// ---- coordinates ----
const Cnk = [];
for (let n = 0; n < 13; n++) { Cnk.push(new Array(13).fill(0)); Cnk[n][0] = 1; for (let k = 1; k <= n; k++) Cnk[n][k] = Cnk[n-1][k-1] + Cnk[n-1][k]; }
function cnk(n, k) { return (k < 0 || k > n) ? 0 : Cnk[n][k]; }
function permIndex(vals) { // Lehmer code
  let idx = 0;
  for (let i = 0; i < vals.length; i++) {
    let cnt = 0;
    for (let j = i + 1; j < vals.length; j++) if (vals[j] < vals[i]) cnt++;
    idx = idx * (vals.length - i) + cnt;
  }
  return idx;
}
function permFromIndex(idx, n) {
  const vals = [], avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    let f = 1; for (let k = 2; k <= n - 1 - i; k++) f *= k;
    const pick = Math.floor(idx / f); idx -= pick * f;
    vals.push(avail.splice(pick, 1)[0]);
  }
  return vals;
}
function combIndex(positions) { // sorted positions -> combination index
  let idx = 0;
  for (let j = 0; j < positions.length; j++) idx += cnk(positions[j], j + 1);
  return idx;
}
function combFromIndex(idx, k, n) {
  const pos = [];
  let rest = idx;
  for (let j = k; j >= 1; j--) {
    let p = j - 1;
    while (cnk(p + 1, j) <= rest) p++;
    pos.unshift(p); rest -= cnk(p, j);
  }
  return pos;
}
function positionsOf(arr, values) {
  const pos = [];
  for (let p = 0; p < arr.length; p++) if (values.includes(arr[p])) pos.push(p);
  return pos;
}
function coordTwist(c) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; }
function coordFlip(c) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + c.eo[i]; return f; }
function coordSlice(c) { return combIndex(positionsOf(c.ep, [8,9,10,11])); }
function coordSlicePerm11880(c) {
  const pos = positionsOf(c.ep, [8,9,10,11]);
  const vals = pos.map(p => c.ep[p] - 8);
  return combIndex(pos) * 24 + permIndex(vals);
}
function coordURFtoDLF(c) {
  const pos = positionsOf(c.cp, [0,1,2,3,4,5]);
  return combIndex(pos) * 720 + permIndex(pos.map(p => c.cp[p]));
}
function coordURtoUL(c) {
  const pos = positionsOf(c.ep, [0,1,2]);
  return combIndex(pos) * 6 + permIndex(pos.map(p => c.ep[p]));
}
function coordUBtoDF(c) {
  const pos = positionsOf(c.ep, [3,4,5]);
  return combIndex(pos) * 6 + permIndex(pos.map(p => c.ep[p] - 3));
}
function coordURtoDF(c) { // edges 0..5 within positions 0..7
  const pos = positionsOf(c.ep, [0,1,2,3,4,5]);
  return combIndex(pos) * 720 + permIndex(pos.map(p => c.ep[p]));
}
function coordSlicePerm(c) { return permIndex([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]); }
function coordParity(c) {
  let inv = 0;
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (c.cp[j] < c.cp[i]) inv++;
  return inv % 2;
}
function coordsOf(c) {
  return {
    twist: coordTwist(c), flip: coordFlip(c), slice: coordSlice(c),
    sp11880: coordSlicePerm11880(c), urf: coordURFtoDLF(c),
    urul: coordURtoUL(c), ubdf: coordUBtoDF(c), parity: coordParity(c),
  };
}
const G1_SLICE = 494; // slice edges in slice positions 8..11

// Cubie builders realising one coordinate (for move-table generation).
function cubieTwist(t) {
  const c = newCube(); let sum = 0;
  for (let i = 6; i >= 0; i--) { c.co[i] = t % 3; sum += c.co[i]; t = Math.floor(t / 3); }
  c.co[7] = (3 - (sum % 3)) % 3; return c;
}
function cubieFlip(f) {
  const c = newCube(); let sum = 0;
  for (let i = 10; i >= 0; i--) { c.eo[i] = f % 2; sum += c.eo[i]; f = Math.floor(f / 2); }
  c.eo[11] = sum % 2; return c;
}
function cubieSlice(s) {
  const c = newCube(); const pos = combFromIndex(s, 4, 12);
  const rest = []; for (let p = 0; p < 12; p++) if (!pos.includes(p)) rest.push(p);
  pos.forEach((p, j) => { c.ep[p] = 8 + j; });
  rest.forEach((p, j) => { c.ep[p] = j; });
  return c;
}
function cubieSlicePerm11880(x) {
  const c = newCube(); const pos = combFromIndex(Math.floor(x / 24), 4, 12);
  const perm = permFromIndex(x % 24, 4);
  const rest = []; for (let p = 0; p < 12; p++) if (!pos.includes(p)) rest.push(p);
  pos.forEach((p, j) => { c.ep[p] = 8 + perm[j]; });
  rest.forEach((p, j) => { c.ep[p] = j; });
  return c;
}
function cubieURFtoDLF(x) {
  const c = newCube(); const pos = combFromIndex(Math.floor(x / 720), 6, 8);
  const perm = permFromIndex(x % 720, 6);
  const rest = []; for (let p = 0; p < 8; p++) if (!pos.includes(p)) rest.push(p);
  pos.forEach((p, j) => { c.cp[p] = perm[j]; });
  rest.forEach((p, j) => { c.cp[p] = 6 + j; });
  return c;
}
function cubieEdgeTriple(x, base) {
  const c = newCube(); const pos = combFromIndex(Math.floor(x / 6), 3, 12);
  const perm = permFromIndex(x % 6, 3);
  const others = []; for (let e = 0; e < 12; e++) if (e < base || e > base + 2) others.push(e);
  const rest = []; for (let p = 0; p < 12; p++) if (!pos.includes(p)) rest.push(p);
  pos.forEach((p, j) => { c.ep[p] = base + perm[j]; });
  rest.forEach((p, j) => { c.ep[p] = others[j]; });
  return c;
}
function cubieURtoDF(x) {
  const c = newCube(); const pos = combFromIndex(Math.floor(x / 720), 6, 8);
  const perm = permFromIndex(x % 720, 6);
  const rest = []; for (let p = 0; p < 8; p++) if (!pos.includes(p)) rest.push(p);
  pos.forEach((p, j) => { c.ep[p] = perm[j]; });
  rest.forEach((p, j) => { c.ep[p] = 6 + j; });
  return c;
}
function cubieSlicePerm(x) {
  const c = newCube(); const perm = permFromIndex(x, 4);
  for (let j = 0; j < 4; j++) c.ep[8 + j] = 8 + perm[j];
  return c;
}

// ---- tables ----
let twistMove, flipMove, sliceMove, sp11880Move, urfMove, urulMove, ubdfMove;
let urdfMove2, spMove2, mergeURtoDF;
let pruneSliceTwist, pruneSliceFlip, pruneTwistFlip, pruneP1, pruneP2;
function buildMoveTable(size, builder, extract, moves) {
  const t = new Uint16Array(size * moves.length);
  for (let x = 0; x < size; x++) {
    const c = builder(x);
    for (let mi = 0; mi < moves.length; mi++) t[x * moves.length + mi] = extract(mul(c, MOVES[moves[mi]]));
  }
  return t;
}
function bfsPrune(size, start, nextFn, moves) {
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size); let qh = 0, qt = 0;
  dist[start] = 0; q[qt++] = start;
  while (qh < qt) {
    const s = q[qh++], d = dist[s] + 1;
    for (let mi = 0; mi < moves.length; mi++) {
      const ns = nextFn(s, mi);
      if (dist[ns] === 255) { dist[ns] = d; q[qt++] = ns; }
    }
  }
  return dist;
}
function bfsPair(sizeA, sizeB, moveA, moveB, startA, startB) {
  const size = sizeA * sizeB;
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size); let qh = 0, qt = 0;
  const start = startA * sizeB + startB;
  dist[start] = 0; q[qt++] = start;
  while (qh < qt) {
    const s = q[qh++], d = dist[s] + 1;
    const a = (s / sizeB) | 0, b = s - a * sizeB;
    const a18 = a * 18, b18 = b * 18;
    for (let m = 0; m < 18; m++) {
      const ns = moveA[a18 + m] * sizeB + moveB[b18 + m];
      if (dist[ns] === 255) { dist[ns] = d; q[qt++] = ns; }
    }
  }
  return dist;
}
function bfsP2(moveTable) {
  const size = 24 * 20160 * 2;
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size); let qh = 0, qt = 0;
  dist[0] = 0; q[qt++] = 0;
  while (qh < qt) {
    const s = q[qh++], d = dist[s] + 1;
    const par = s & 1, rest = s >> 1;
    const sp = (rest / 20160) | 0, x = rest - sp * 20160;
    const sp10 = sp * 10, x10 = x * 10;
    for (let mi = 0; mi < 10; mi++) {
      const m = P2MOVES[mi];
      const ns = (spMove2[sp10 + mi] * 20160 + moveTable[x10 + mi]) * 2 + (par ^ ((m % 3) !== 1 ? 1 : 0));
      if (dist[ns] === 255) { dist[ns] = d; q[qt++] = ns; }
    }
  }
  return dist;
}
function buildTables() {
  const all = []; for (let m = 0; m < 18; m++) all.push(m);
  twistMove = buildMoveTable(2187, cubieTwist, coordTwist, all);
  flipMove = buildMoveTable(2048, cubieFlip, coordFlip, all);
  sliceMove = buildMoveTable(495, cubieSlice, coordSlice, all);
  sp11880Move = buildMoveTable(11880, cubieSlicePerm11880, coordSlicePerm11880, all);
  urfMove = buildMoveTable(20160, cubieURFtoDLF, coordURFtoDLF, all);
  urulMove = buildMoveTable(1320, x => cubieEdgeTriple(x, 0), coordURtoUL, all);
  ubdfMove = buildMoveTable(1320, x => cubieEdgeTriple(x, 3), coordUBtoDF, all);
  urdfMove2 = buildMoveTable(20160, cubieURtoDF, coordURtoDF, P2MOVES);
  spMove2 = buildMoveTable(24, cubieSlicePerm, coordSlicePerm, P2MOVES);
  mergeURtoDF = new Uint16Array(1320 * 1320);
  {
    const posA = [], valA = [], posB = [], valB = [];
    for (let a = 0; a < 1320; a++) {
      const ca = cubieEdgeTriple(a, 0);
      const p = positionsOf(ca.ep, [0,1,2]);
      posA.push(p); valA.push(p.map(x => ca.ep[x]));
      const cb = cubieEdgeTriple(a, 3);
      const q = positionsOf(cb.ep, [3,4,5]);
      posB.push(q); valB.push(q.map(x => cb.ep[x]));
    }
    for (let a = 0; a < 1320; a++) {
      const pa = posA[a], va = valA[a];
      if (pa[2] >= 8) continue;
      for (let b = 0; b < 1320; b++) {
        const pb = posB[b], vb = valB[b];
        if (pb[2] >= 8) continue;
        if (pa[0] === pb[0] || pa[0] === pb[1] || pa[0] === pb[2] || pa[1] === pb[0] || pa[1] === pb[1] || pa[1] === pb[2] || pa[2] === pb[0] || pa[2] === pb[1] || pa[2] === pb[2]) continue;
        const pos = [], val = [];
        let i = 0, j = 0;
        while (i < 3 && j < 3) {
          if (pa[i] < pb[j]) { pos.push(pa[i]); val.push(va[i]); i++; }
          else { pos.push(pb[j]); val.push(vb[j]); j++; }
        }
        while (i < 3) { pos.push(pa[i]); val.push(va[i]); i++; }
        while (j < 3) { pos.push(pb[j]); val.push(vb[j]); j++; }
        mergeURtoDF[a * 1320 + b] = combIndex(pos) * 720 + permIndex(val);
      }
    }
  }
  pruneSliceTwist = bfsPair(495, 2187, sliceMove, twistMove, G1_SLICE, 0);
  pruneSliceFlip = bfsPair(495, 2048, sliceMove, flipMove, G1_SLICE, 0);
  pruneTwistFlip = bfsPair(2187, 2048, twistMove, flipMove, 0, 0);
  const urf2 = new Uint16Array(20160 * 10);
  for (let x = 0; x < 20160; x++) for (let mi = 0; mi < 10; mi++) urf2[x * 10 + mi] = urfMove[x * 18 + P2MOVES[mi]];
  pruneP1 = bfsP2(urf2);
  pruneP2 = bfsP2(urdfMove2);
}
function lb1(twist, flip, slice) {
  const a = pruneSliceTwist[slice * 2187 + twist];
  const b = pruneSliceFlip[slice * 2048 + flip];
  const c = pruneTwistFlip[twist * 2048 + flip];
  return Math.max(a, b, c);
}
function lb2(urf, urdf, sp, parity) {
  const a = pruneP1[(sp * 20160 + urf) * 2 + parity];
  const b = pruneP2[(sp * 20160 + urdf) * 2 + parity];
  return Math.max(a, b);
}

// ---- search ----
const S = { nodes: 0, budget: 0, aborted: false };
let p2path = [], p2found = [];
function phase2DFS(depth, limit, urf, urdf, sp, parity, prevFace) {
  if (urf === 0 && urdf === 0 && sp === 0) { p2found = p2path.slice(); return true; }
  if (depth === limit) return false;
  if (depth + lb2(urf, urdf, sp, parity) > limit) return false;
  S.nodes++;
  if (S.nodes > S.budget) { S.aborted = true; return false; }
  const cand = [];
  for (let mi = 0; mi < 10; mi++) {
    const m = P2MOVES[mi], face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
    const npar = parity ^ ((m % 3) !== 1 ? 1 : 0);
    const nurf = urfMove[urf * 18 + m], nurdf = urdfMove2[urdf * 10 + mi], nsp = spMove2[sp * 10 + mi];
    cand.push([lb2(nurf, nurdf, nsp, npar), mi, nurf, nurdf, nsp, npar]);
  }
  cand.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  for (const [, mi, nurf, nurdf, nsp, npar] of cand) {
    const m = P2MOVES[mi];
    p2path.push(m);
    if (phase2DFS(depth + 1, limit, nurf, nurdf, nsp, npar, (m / 3) | 0)) return true;
    p2path.pop();
    if (S.aborted) return false;
  }
  return false;
}
function phase2Search(urf, urdf, sp, parity, limit) {
  if (lb2(urf, urdf, sp, parity) > limit) return null;
  p2path = [];
  return phase2DFS(0, limit, urf, urdf, sp, parity, -1) ? p2found : null;
}
let p1path = [], p1found = null;
let enumBest = 99, enumBestSeq = null;
function phase2Optimal(urf, urdf, sp, parity, maxLimit) {
  for (let limit = lb2(urf, urdf, sp, parity); limit <= maxLimit; limit++) {
    const r = phase2Search(urf, urdf, sp, parity, limit);
    if (r) return r;
    if (S.aborted) return null;
  }
  return null;
}
function phase1DFS(depth, d1bound, twist, flip, slice, urf, urul, ubdf, sp11880, parity, prevFace) {
  S.nodes++;
  if (S.nodes > S.budget) { S.aborted = true; return; }
  if (twist === 0 && flip === 0 && slice === G1_SLICE) {
    if (depth === d1bound) {
      const urdf = mergeURtoDF[urul * 1320 + ubdf];
      const sp = sp11880 % 24;
      if (depth + lb2(urf, urdf, sp, parity) < enumBest) {
        const r = phase2Optimal(urf, urdf, sp, parity, enumBest - 1 - depth);
        if (r && depth + r.length < enumBest) {
          enumBest = depth + r.length;
          enumBestSeq = p1path.concat(r);
        }
      }
    }
    return;
  }
  if (depth === d1bound) return;
  const b = lb1(twist, flip, slice);
  if (depth + b > d1bound) return;
  if (depth + b >= enumBest) return;
  // candidate moves ordered by child lower bound
  const cand = [];
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
    const nt = twistMove[twist * 18 + m], nf = flipMove[flip * 18 + m], ns = sliceMove[slice * 18 + m];
    cand.push([lb1(nt, nf, ns), m, nt, nf, ns]);
  }
  cand.sort((a, b2) => a[0] - b2[0] || a[1] - b2[1]);
  for (const [, m, nt, nf, ns] of cand) {
    p1path.push(m);
    const npar = parity ^ ((m % 3) !== 1 ? 1 : 0);
    phase1DFS(depth + 1, d1bound, nt, nf, ns, urfMove[urf * 18 + m], urulMove[urul * 18 + m], ubdfMove[ubdf * 18 + m], sp11880Move[sp11880 * 18 + m], npar, (m / 3) | 0);
    p1path.pop();
    if (S.aborted) return;
  }
}
// Anytime enumeration: returns the best solution with length < bestLimit
// found within budget (moves null when none). aborted=false means the
// variant is proven to have no solution < bestLimit (within two-phase).
// startD1 resumes the d1 frontier: trees below startD1 were fully explored
// by earlier attempts at a bestLimit >= the current one.
function enumerateAttempt(coords, bestLimit, budget, startD1 = 0) {
  S.nodes = 0; S.budget = budget; S.aborted = false;
  enumBest = bestLimit; enumBestSeq = null;
  const lb = lb1(coords.twist, coords.flip, coords.slice);
  let nextD1 = Math.max(lb, startD1);
  for (let d1 = nextD1; d1 < enumBest; d1++) {
    p1path = [];
    phase1DFS(0, d1, coords.twist, coords.flip, coords.slice, coords.urf, coords.urul, coords.ubdf, coords.sp11880, coords.parity, -1);
    nextD1 = d1;
    if (S.aborted) break;
    nextD1 = d1 + 1;
  }
  return { moves: enumBestSeq, nodes: S.nodes, aborted: S.aborted, nextD1 };
}
function firstSolution(coords, budget) {
  const r = enumerateAttempt(coords, 99, budget);
  return { moves: r.moves, nodes: r.nodes, aborted: r.aborted, nextD1: r.nextD1 };
}

// ---- rotations / variants ----
function rotationCubies() {
  // 24 proper rotations from 3D facelet geometry.
  const facelets = [];
  const normals = [[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]]; // U R F D L B
  for (let f = 0; f < 6; f++) {
    const n = normals[f];
    const up = f === 0 ? [0,0,-1] : f === 3 ? [0,0,1] : [0,1,0];
    const right = [up[1]*n[2]-up[2]*n[1], up[2]*n[0]-up[0]*n[2], up[0]*n[1]-up[1]*n[0]];
    for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
      const pos = [n[0]+right[0]*(c-1)-up[0]*(r-1), n[1]+right[1]*(c-1)-up[1]*(r-1), n[2]+right[2]*(c-1)-up[2]*(r-1)];
      facelets.push({ pos, n, f });
    }
  }
  const mats = [];
  const axes = [[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]];
  for (const a of axes) for (const b of axes) {
    if (a[0]*b[0]+a[1]*b[1]+a[2]*b[2] !== 0) continue;
    const c = [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]];
    mats.push([a, b, c]); // columns: images of x,y,z
  }
  const rots = [];
  for (const M of mats) {
    const apply = v => [M[0][0]*v[0]+M[1][0]*v[1]+M[2][0]*v[2], M[0][1]*v[0]+M[1][1]*v[1]+M[2][1]*v[2], M[0][2]*v[0]+M[1][2]*v[1]+M[2][2]*v[2]];
    const s = new Array(54);
    facelets.forEach((fl, i) => {
      const p2 = apply(fl.pos), n2 = apply(fl.n);
      const j = facelets.findIndex(g => g.pos[0]===p2[0]&&g.pos[1]===p2[1]&&g.pos[2]===p2[2]&&g.n[0]===n2[0]&&g.n[1]===n2[1]&&g.n[2]===n2[2]);
      s[j] = FACES[fl.f];
    });
    rots.push(parseFacelets(s.join('')));
  }
  return rots;
}
function buildVariants() {
  const rots = rotationCubies();
  const variants = [];
  const seenUp = new Set();
  for (const R of rots) {
    const upFace = CCOL[R.cp[0]][R.co[0]];
    if (seenUp.has(upFace)) continue;
    seenUp.add(upFace);
    const Rinv = invCube(R);
    // move map: variant move m' -> original move m with R^-1 m' R = m (cubie match)
    const map = [];
    for (let mp = 0; mp < 18; mp++) {
      const conj = mul(mul(Rinv, MOVES[mp]), R);
      let found = -1;
      for (let m = 0; m < 18; m++) {
        const mm = MOVES[m];
        if (mm.cp.every((v, i) => v === conj.cp[i]) && mm.co.every((v, i) => v === conj.co[i]) && mm.ep.every((v, i) => v === conj.ep[i]) && mm.eo.every((v, i) => v === conj.eo[i])) { found = m; break; }
      }
      map.push(found);
    }
    variants.push({ R, Rinv, map, inverse: false });
    variants.push({ R, Rinv, map, inverse: true });
  }
  return variants;
}
function variantCubie(cubie, v) {
  let g = mul(mul(v.R, cubie), v.Rinv);
  if (v.inverse) g = invCube(g);
  return g;
}
function variantCoords(cubie, v) {
  return coordsOf(variantCubie(cubie, v));
}
function variantToOriginal(moves, v) {
  let ms = moves;
  if (v.inverse) ms = invertMoves(ms);
  return ms.map(m => v.map[m]);
}

// ---- post-optimisation ----
function simplify(moves, cubie) {
  const q = m => (m % 3) + 1; // quarter units 1,2,3
  let ms = moves.slice();
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i + 1 < ms.length; i++) {
      const f1 = (ms[i] / 3) | 0, f2 = (ms[i+1] / 3) | 0;
      if (f1 === f2) {
        const s = (q(ms[i]) + q(ms[i+1])) % 4;
        if (s === 0) ms.splice(i, 2); else ms.splice(i, 2, f1 * 3 + (s - 1));
        changed = true; break;
      }
      if (i + 2 < ms.length) {
        const f3 = (ms[i+2] / 3) | 0;
        if (f3 === f1 && f2 % 3 === f1 % 3) {
          const s = (q(ms[i]) + q(ms[i+2])) % 4;
          const mid = ms[i+1];
          if (s === 0) ms.splice(i, 3, mid); else ms.splice(i, 3, f1 * 3 + (s - 1), mid);
          changed = true; break;
        }
      }
    }
  }
  if (ms.length < moves.length && isSolvedCubie(applyMoves(cubie, ms))) return ms;
  return moves;
}

// ---- driver ----
const GLOBAL_BUDGET = 500000000;
const CHUNK0 = 2000000;
function expectedGain(m) {
  if (m <= 14) return 0;
  let g = 0;
  for (const par of [14, 15, 16]) {
    const sc = x => x <= par ? 1000 : 200 + 800 * (par / x) * (par / x);
    g += sc(m - 1) - sc(m);
  }
  return g / 3;
}
const WASM_B64 = 'AGFzbQEAAAABOQlgAX8Bf2AAAX9gAAF8YAAAYAR/f39/AX9gAX8AYAh/f39/f39/fAF/YAJ/fwBgB39/f39/f38BfwMREAABAQECAQEDAQAEBQYHBwgFBAEAnwIGCQF/AUGAgIACCweWAQwGbWVtb3J5AgAJdGFibGVfcHRyAAAJb3V0X21vdmVzAAEJY3ViaWVfcHRyAAIMY3ViaWVfZXBfcHRyAAMKbm9kZXNfdXNlZAAECHdhc19kb25lAAUIbW92ZV9wdHIABgpsb2FkX21vdmVzAAcMZGVidWdfY29vcmRzAAgLc3RhdGVfcmVzZXQACwllbnVtZXJhdGUADAq8PRAlAQF/QQAhAQJAIABBC0sNACAAQQJ0QciEgIIAaigCACEBCyABCwgAQeDBq4gACwgAQeDDq4gACwgAQYDEq4gACwsAQQArA7DEq4gACwsAQQAoArjEq4gACwgAQcDEq4gAC8EDAQN/QQAhAEGg1KuIACEBQeDPq4gAIQIDQCACIABBwMSriABqKAIANgIAIAJBBGogAEHExKuIAGooAgA2AgAgAkEIaiAAQcjEq4gAaigCADYCACACQQxqIABBzMSriABqKAIANgIAIAJBEGogAEHQxKuIAGooAgA2AgAgAkEUaiAAQdTEq4gAaigCADYCACACQRhqIABB2MSriABqKAIANgIAIAJBHGogAEHcxKuIAGooAgA2AgAgASAAQeDEq4gAaigCADYCACABQQRqIABB5MSriABqKAIANgIAIAFBCGogAEHoxKuIAGooAgA2AgAgAUEMaiAAQezEq4gAaigCADYCACABQRBqIABB8MSriABqKAIANgIAIAFBFGogAEH0xKuIAGooAgA2AgAgAUEYaiAAQfjEq4gAaigCADYCACABQRxqIABB/MSriABqKAIANgIAIAFBIGogAEGAxauIAGooAgA2AgAgAUEkaiAAQYTFq4gAaigCADYCACABQShqIABBiMWriABqKAIANgIAIAFBLGogAEGMxauIAGooAgA2AgAgAkEgaiECIAFBMGohASAAQdAAaiIAQaALRw0ACwunAQEEf0EAQeDDq4gAEImAgIAANgLgwauIAEEAQYDEq4gAQQBBAUECEIqAgIAANgLkwauIAEEAQYDEq4gAQQNBBEEFEIqAgIAANgLowauIAEEAQQAoAqzEq4gAIgBBACgCpMSriAAiAUhBACgCqMSriAAiAiABSGogAUEAKAKgxKuIACIDSCACIANIaiAAIANIakEDbGpBAXQgACACSHI2AuzBq4gAQQQLtAQBC38jgICAgABBIGshAUEAIQICQCAAKAIAQQVKDQAgAUEANgIAQQEhAgsCQCAAKAIEQQVKDQAgASACQQJ0ckEBNgIAIAJBAWohAgsCQCAAKAIIQQVKDQAgASACQQJ0ckECNgIAIAJBAWohAgsCQCAAKAIMQQVKDQAgASACQQJ0akEDNgIAIAJBAWohAgsCQCAAKAIQQQVKDQAgASACQQJ0akEENgIAIAJBAWohAgsCQCAAKAIUQQVKDQAgASACQQJ0akEFNgIAIAJBAWohAgsCQCAAKAIYQQVKDQAgASACQQJ0akEGNgIAIAJBAWohAgsCQCAAKAIcQQVKDQAgASACQQJ0akEHNgIACyAAIAEoAhAiA0ECdGooAgAiAiAAIAEoAgwiBEECdGooAgAiBUggACABKAIUIgZBAnRqKAIAIgcgBUhqIAUgACABKAIIIghBAnRqKAIAIglIIAIgCUhqIAcgCUhqIAkgACABKAIEIgpBAnRqKAIAIgtIIAUgC0hqIAIgC0hqIAcgC0hqIAsgACABKAIAIgFBAnRqKAIAIgBIIAkgAEhqIAUgAEhqIAIgAEhqIAcgAEhqQQVsakECdGpBA2xqQQF0IAcgAkhyIApBJGxBiICAggBqKAIAIAFBJGxBhICAggBqKAIAaiAIQSRsQYyAgIIAaigCAGogBEEkbEGQgICCAGooAgBqIANBJGxBlICAggBqKAIAaiAGQSRsQZiAgIIAaigCAGpB0AVsaguvBgEFfwJAAkAgACgCACIEIAFHDQBBACEFQX8hBEF/IQYMAQsCQAJAIAQgAkcNAEEAIQZBfyEEDAELQX8hBkF/QQAgBCADRxshBAtBfyEFCwJAAkAgACgCBCIHIAFHDQBBASEFDAELAkAgByACRw0AQQEhBgwBC0EBIAQgByADRhshBAsCQAJAIAAoAggiByABRw0AQQIhBQwBCwJAIAcgAkcNAEECIQYMAQtBAiAEIAcgA0YbIQQLAkACQCAAKAIMIgcgAUcNAEEDIQUMAQsCQCAHIAJHDQBBAyEGDAELQQMgBCAHIANGGyEECwJAAkAgACgCECIHIAFHDQBBBCEFDAELAkAgByACRw0AQQQhBgwBC0EEIAQgByADRhshBAsCQAJAIAAoAhQiByABRw0AQQUhBQwBCwJAIAcgAkcNAEEFIQYMAQtBBSAEIAcgA0YbIQQLAkACQCAAKAIYIgcgAUcNAEEGIQUMAQsCQCAHIAJHDQBBBiEGDAELQQYgBCAHIANGGyEECwJAAkAgACgCHCIHIAFHDQBBByEFDAELAkAgByACRw0AQQchBgwBC0EHIAQgByADRhshBAsCQAJAIAAoAiAiByABRw0AQQghBQwBCwJAIAcgAkcNAEEIIQYMAQtBCCAEIAcgA0YbIQQLAkACQCAAKAIkIgcgAUcNAEEJIQUMAQsCQCAHIAJHDQBBCSEGDAELQQkgBCAHIANGGyEECwJAAkAgACgCKCIHIAFHDQBBCiEFDAELAkAgByACRw0AQQohBgwBC0EKIAQgByADRhshBAtBCyEHAkAgACgCLCIIIAFGDQAgBEELIAQgCCADRhsgCCACRiIBGyEEQQsgBiABGyIBIAUgASAFShshByABIAUgASAFSBshBgsgACAEIAYgBCAGShsiASAHIAEgB0gbIgVBAnRqKAIAIgIgACAEIAYgBCAGSBsiBEECdGooAgAiBkggACABIAcgASAHShsiAUECdGooAgAiACAGSGpBAXQgACACSHIgBUEEdEHYgoCCAGooAgAgBEEEdEHUgoCCAGooAgBqIAFBBHRB3IKAggBqKAIAakEGbGoLQQAgAEHAzQBsIgBBuN2riABqQQA2AgAgAEGA26uIAGpBADYCACAAQbzdq4gAakEANgIAIABBtN2riABqQQA2AgAL0Q0DBH8BfAt/AkACQCAAQcDNAGwiCEGA26uIAGoiCSgCAA0AIAlBATYCACAIQYTbq4gAakEAKALgw6uIADYCACAIQYjbq4gAakEAKALkw6uIADYCACAIQYzbq4gAakEAKALow6uIADYCACAIQZDbq4gAakEAKALsw6uIADYCACAIQZTbq4gAakEAKALww6uIADYCACAIQZjbq4gAakEAKAL0w6uIADYCACAIQZzbq4gAakEAKAL4w6uIADYCACAIQaDbq4gAakEAKAL8w6uIADYCACAIQaTbq4gAakEAKAKAxKuIADYCACAIQajbq4gAakEAKAKExKuIADYCACAIQazbq4gAakEAKAKIxKuIADYCACAIQbDbq4gAakEAKAKMxKuIADYCACAIQbTbq4gAakEAKAKQxKuIADYCACAIQbjbq4gAakEAKAKUxKuIADYCACAIQbzbq4gAakEAKAKYxKuIADYCACAIQcDbq4gAakEAKAKcxKuIADYCACAIQcTbq4gAakEAKAKgxKuIADYCACAIQcjbq4gAakEAKAKkxKuIADYCACAIQczbq4gAakEAKAKoxKuIADYCACAIQezbq4gAakEANgIAIAhB6NuriABqIgogBjYCACAIQeTbq4gAaiAFNgIAIAhB4NuriABqIAQ2AgAgCEHc26uIAGogAzYCACAIQdjbq4gAaiACNgIAIAhB1NuriABqIAE2AgAgCEG03auIAGpCADcCACAIQbzdq4gAakEANgIAIAhB0NuriABqQQAoAqzEq4gANgIAIAhBsN2riABqIANBixFsIAFqQZCIpIQAai0AACIIIANBC3QgAmpB4JHmhABqLQAAIgYgCCAGSxsiCCABQQt0IAJqQeCBpIUAai0AACIGIAggBksbNgIADAELIAhB6NuriABqIgooAgAgBkwNACAKIAY2AgALQQAhCEEAQgA3A4Cb+YgAQQBBADYCuMSriAACQAJAAkAgAEHAzQBsQbjdq4gAaiILKAIADQBEAAAAAAAAAAAhDCAHRAAAAAAAAAAAZEUNASAAQcDNAGwiDUG83auIAGohAiANQeTbq4gAaiEOIA1B4NuriABqIQ8gDUHc26uIAGohECANQdjbq4gAaiERIA1B1NuriABqIRIgDUHA3auIAGohCCANQbDdq4gAaiETIA1BtN2riABqIQFEAAAAAAAAAAAhDANAAkAgASgCAA0AAkAgEygCACAKKAIASA0AQQEhCCALQQE2AgAMBAsgCEF/NgIcIAhC/////w83AhQgAkEBNgIAIAggEigCACIGNgIAIAggESgCACIDNgIEIAggECgCACIFNgIIIAggDygCADYCDCAIIA4oAgA2AhACQCAGDQAgAw0AIAVB7gNHDQAgCUEAEI2AgIAACyAJIAgQjoCAgAAgAUEBNgIACwJAAkAgAigCACIDDQAgAUEANgIAIBMgEygCAEEBajYCAAwBCwJAIA0gA0F/aiIEQZADbCIUaiIGQeTdq4gAaiIVKAIAIgUgBkHg3auIAGooAgBIDQAgAiAENgIADAELIBUgBUEBajYCACAIIBRqIhQgBUECdGoiBUEoaigCACEEIAggA0GQA2xqIgYgBUHwAGooAgAiFTYCACAGIAVBuAFqKAIAIhY2AgQgBiAFQYACaigCACIXNgIIQQBBACsDgJv5iABEAAAAAAAA8D+gOQOAm/mIACAGIAVByAJqKAIANgIMIAIgA0EBajYCACAGIBQoAhhBAWoiBTYCGCAGIAQ2AhwgBiAUKAIQIAQgBEEDbSIDQX1sakEBR3M2AhAgBiADNgIUAkAgFQ0AIBYNACAXQe4DRw0AIAkgBRCNgICAAAsgCSAGEI6AgIAAC0EAKwOAm/mIACIMIAdjDQALIAsoAgBBAEchCAwBC0EAQQE2ArjEq4gAQQBCADcDsMSriAAMAQtBACAMOQOwxKuIAEEAIAg2ArjEq4gACwJAIABBwM0AbEHs26uIAGooAgAiCUEBSA0AIAlBA3EhA0EAIQICQCAJQQRJDQAgCUH8////B3EhASAAQcDNAGxBgNuriABqIQVBACEIQQAhAgNAIAhB4MGriABqIAUgCGoiBkHwAGooAgA2AgAgCEHkwauIAGogBkH0AGooAgA2AgAgCEHowauIAGogBkH4AGooAgA2AgAgCEHswauIAGogBkH8AGooAgA2AgAgCEEQaiEIIAEgAkEEaiICRw0ACwsgA0UNACACQQJ0IQggAEHAzQBsQfDbq4gAaiEGA0AgCEHgwauIAGogBiAIaigCADYCACAIQQRqIQggA0F/aiIDDQALCyAJC5ENARd/I4CAgIAAQdAAayICJICAgIAAIAIgACkCBDcDMCACIABBDGopAgA3AzggAiAAQRRqKQIANwNAIAIgAEEcaikCADcDSCACIAApAiQ3AwAgAiAAQSxqKQIANwMIIAIgAEE0aikCADcDECACIABBPGooAgA2AhggAiAAQcAAaigCADYCHCACIABBxABqKAIAIgM2AiAgAiAAQcgAaigCACIENgIkIAIgAEHMAGooAgAiBTYCKCACIABB0ABqKAIAIgY2AiwCQCABQQFIDQAgAEHsBWohByABIQgDQCACIAcoAgAiCUEwbCIKQaDUq4gAaigCAEECdGooAgAhCyACIApBpNSriABqKAIAQQJ0aigCACEMIAIgCkGo1KuIAGooAgBBAnRqKAIAIQ0gAiAKQazUq4gAaigCAEECdGooAgAhDiAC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NgIAIAIgDWogCyAKIAsgCksbIgQgByAEIAdLGzYCACAJQQFqIQkLIABBAmohACADQQFqIgNBEkcNAAsCQCAJQQJIDQBBACEMQQEhCwNAIAIgC0ECdCIAaigCACEIIAEgAGoiAEHIAmooAgAhDSAAQYACaigCACEOIABBuAFqKAIAIQ8gAEHwAGooAgAhECAAQShqKAIAIQogDCEDIAshBQJAA0ACQAJAIAIgA2oiBigCACIEIAhMDQAgASADakEoaigCACEHDAELIAQgCEcNAiABIANqQShqKAIAIgcgCkwNAgsgASADaiIAQSxqIAc2AgAgBkEEaiAENgIAIABB9ABqIABB8ABqKAIANgIAIABBvAFqIABBuAFqKAIANgIAIABBhAJqIABBgAJqKAIANgIAIABBzAJqIABByAJqKAIANgIAIANBfGohAyAFQX9qIgVBAWpBAUoNAAtBACEFCyACIAVBAnQiAGogCDYCACABIABqIgBBKGogCjYCACAAQfAAaiAQNgIAIABBuAFqIA82AgAgAEGAAmogDjYCACAAQcgCaiANNgIAIAxBBGohDCALQQFqIgsgCUcNAAsLIAEgCTYCIAsL2QoBC38jgICAgABBoAJrIgckgICAgAACQAJAIAMgAnIgBHINAEEBIQgCQCAAQQFIDQAgAEEDcSEDQQAhBAJAIABBBEkNACAAQfz///8HcSEJQQAhAkEAIQQDQCACQZCb+YgAaiACQYCc+YgAaigCADYCACACQZSb+YgAaiACQYSc+YgAaigCADYCACACQZib+YgAaiACQYic+YgAaigCADYCACACQZyb+YgAaiACQYyc+YgAaigCADYCACACQRBqIQIgCSAEQQRqIgRHDQALCyADRQ0AIARBAnQhAgNAIAJBkJv5iABqIAJBgJz5iABqKAIANgIAIAJBBGohAiADQX9qIgMNAAsLQQAgADYC8Jv5iAAMAQtBACEIIAAgAUYNACAEQcCdAWwiCSACakEBdCAFakHgsbWHAGotAAAiCiAJIANqQQF0IAVqQeC58IcAai0AACIJIAogCUsbIABqIAFKDQBBAEEAKwOAm/mIAEQAAAAAAADwP6A5A4Cb+YgAIAJBEmwhCyAGQQNwIQwgA0EUbEGw3baCAGohAyAEQRRsQbCrz4IAaiEEQaCEgIIAIQJBACENQQAhCQNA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7QAGn5ME7QACn5ME7QIBn5ME7gIAAC8DAAASAO0ABp+TBO0AAp+TBO0AAJ+TBAAAAAAAAAAA/////wcFAADyAgAA9QIAAAQA7QIAnwAAAAAAAAAA/////wcFAAD7AgAALgMAAAQA7QIAnwAAAAAAAAAA/////wcFAAAqAwAALQMAAAQA7QIBnwAAAAAAAAAA/////3oIAAAbAAAAHQAAAAQA7QIAnx0AAADjBQAABADtAAmfAAAAAAAAAAD/////eggAAAAAAADBAgAABADtAAafAAAAAAAAAAD/////eggAAAAAAACGAwAABADtAAWfmAUAALEFAAAEAO0ABZ8AAAAAAAAAAP////96CAAAAAAAAIYDAAAEAO0ABJ+YBQAAsQUAAAQA7QAEnwAAAAAAAAAA/////3oIAAAAAAAAhgMAAAQA7QADn5gFAACxBQAABADtAAOfAAAAAAAAAAD/////eggAAAAAAACGAwAABADtAAKfmAUAALEFAAAEAO0AAp8AAAAAAAAAAP////96CAAAAAAAAIYDAAAEAO0AAZ+YBQAAsQUAAAQA7QABnwAAAAAAAAAA/////3oIAAApAAAAPgAAAAMAEQCfPgAAAFMAAAADABEBn1MAAABoAAAAAwARAp9oAAAAfQAAAAMAEQOffQAAAJIAAAADABEEn5IAAACnAAAAAwARBZ+nAAAAvAAAAAMAEQafvAAAANEAAAADABEHn9EAAACmAgAAAwARCJ8AAAAAAAAAAP////96CAAA0QAAAOYAAAADABEAn+YAAAD7AAAAAwARAZ/7AAAAEAEAAAMAEQKfEAEAACUBAAADABEDnyUBAAA6AQAAAwARBJ86AQAATwEAAAMAEQWfTwEAAGQBAAADABEGn2QBAAB5AQAAAwARB595AQAAjgEAAAMAEQifjgEAAKMBAAADABEJn6MBAAAOAgAAAwARCp8OAgAAOAIAAAMAEQyfOAIAAKYCAAADABELnwAAAAAAAAAA/////3oIAAB9AgAAfwIAAAgA7QICEP8BGp9/AgAApgIAAAgA7QAGEP8BGp8AAAAAAAAAAP////96CAAAaQIAAGsCAAAIAO0CARD/ARqfawIAAKYCAAAIAO0ACBD/ARqfAAAAAAAAAAD/////eggAAIUCAACHAgAACADtAgEQ/wEan4cCAACmAgAACADtAAgQ/wEanwAAAAAAAAAA/////3oIAACZAgAAmwIAAAgA7QICEP8BGp+bAgAApgIAAAgA7QAGEP8BGp8AAAAAAAAAAP////96CAAArgQAAHoFAAAEAO0ABJ8AAAAAAAAAAP////96CAAAtwQAALkEAAAEAO0CAJ+5BAAAegUAAAQA7QAGnwAAAAAAAAAA/////3oIAACDBgAAhQYAAAQA7QIBn4UGAACIBgAABADtAAKfAAAAAAAAAAD/////TQ8AABUAAAAfAAAAAwARAJ8fAAAALAAAAAMAEQKfLAAAADkAAAADABEEnzkAAABGAAAAAwARBp9GAAAAzgAAAAMAEQifAAAAAAAAAAD/////TQ8AAEYAAABQAAAAAwARAJ9QAAAAXQAAAAMAEQKfXQAAAGoAAAADABEEn2oAAAB3AAAAAwARBp93AAAAhQAAAAMAEQefhQAAAJUAAAADABEIn5UAAAClAAAAAwARCZ+lAAAAtQAAAAMAEQqftQAAAMUAAAADABELn8UAAADOAAAAAwARDJ8AAAAAAAAAAP////9NDwAAAAAAAJEGAAAEAO0AAZ8AAAAAAAAAAP////9NDwAAxQAAANoAAAADABEBnwAAAAAAAAAA/////00PAADjAAAA5QAAAAQA7QIBn+UAAABoAwAABADtAAmfAAAAAAAAAAD/////TQ8AAPoBAAAZAgAAAwARAJ8ZAgAAMwIAAAMAEQGfMwIAAE0CAAADABECn00CAABnAgAAAwARA59nAgAAgQIAAAMAEQSfgQIAAJsCAAADABEFn5sCAAC1AgAAAwARBp+1AgAAaAMAAAMAEQefAAAAAAAAAAD/////TQ8AANwAAAD9AAAAAwARAJ/9AAAAFAEAAAMAEQGfFAEAACsBAAADABECnysBAABCAQAAAwARA59CAQAAWQEAAAMAEQSfWQEAAHABAAADABEFn3ABAACHAQAAAwARBp+HAQAAngEAAAMAEQefngEAALUBAAADABEIn7UBAADMAQAAAwARCZ/MAQAA4wEAAAMAEQqf4wEAAPwCAAADABELn/wCAABoAwAAAwARDJ8AAAAAAAAAAP////9NDwAA/QAAABQBAAAGAO0AC5+TBBQBAAArAQAADADtAAufkwTtAAyfkwQrAQAAQgEAABIA7QALn5ME7QAMn5ME7QANn5MEQgEAAFkBAAAYAO0AC5+TBO0ADJ+TBO0ADZ+TBO0ADp+TBFkBAABwAQAAHgDtAAufkwTtAAyfkwTtAA2fkwTtAA6fkwTtAA+fkwRwAQAAhwEAACQA7QALn5ME7QAMn5ME7QANn5ME7QAOn5ME7QAPn5ME7QAQn5MEhwEAAJ4BAAAqAO0AC5+TBO0ADJ+TBO0ADZ+TBO0ADp+TBO0AD5+TBO0AEJ+TBO0AEZ+TBJ4BAAC1AQAAMADtAAufkwTtAAyfkwTtAA2fkwTtAA6fkwTtAA+fkwTtABCfkwTtABGfkwTtABKfkwS1AQAAzAEAADYA7QALn5ME7QAMn5ME7QANn5ME7QAOn5ME7QAPn5ME7QAQn5ME7QARn5ME7QASn5ME7QADn5MEzAEAAOMBAAA8AO0AC5+TBO0ADJ+TBO0ADZ+TBO0ADp+TBO0AD5+TBO0AEJ+TBO0AEZ+TBO0AEp+TBO0AA5+TBO0ABJ+TBOMBAAD6AQAAQgDtAAufkwTtAAyfkwTtAA2fkwTtAA6fkwTtAA+fkwTtABCfkwTtABGfkwTtABKfkwTtAAOfkwTtAASfkwTtAAWfkwT6AQAAaAMAAEgA7QALn5ME7QAMn5ME7QANn5ME7QAOn5ME7QAPn5ME7QAQn5ME7QARn5ME7QASn5ME7QADn5ME7QAEn5ME7QAFn5ME7QAGn5MEAAAAAAAAAAD/////TQ8AABkCAAAzAgAABgDtAAmfkwQzAgAATQIAAAwA7QAJn5ME7QATn5METQIAAGcCAAASAO0ACZ+TBO0AE5+TBO0AFJ+TBGcCAACBAgAAGADtAAmfkwTtABOfkwTtABSfkwTtABWfkwSBAgAAmwIAAB4A7QAJn5ME7QATn5ME7QAUn5ME7QAVn5ME7QAWn5MEmwIAALUCAAAkAO0ACZ+TBO0AE5+TBO0AFJ+TBO0AFZ+TBO0AFp+TBO0AF5+TBLUCAADPAgAAKgDtAAmfkwTtABOfkwTtABSfkwTtABWfkwTtABafkwTtABefkwTtABifkwTPAgAA0gIAADAA7QAJn5ME7QATn5ME7QAUn5ME7QAVn5ME7QAWn5ME7QAXn5ME7QAYn5ME7QIBn5ME0gIAAGgDAAAqAO0ACZ+TBO0AE5+TBO0AFJ+TBO0AFZ+TBO0AFp+TBO0AF5+TBO0AGJ+TBAAAAAAAAAAA/////00PAAC1AgAA0gIAAAMAEQef0gIAANkCAAADABEGn9kCAADgAgAAAwARBZ/gAgAA5wIAAAMAEQSf5wIAAO4CAAADABEDn+4CAAD1AgAAAwARAp/1AgAA/AIAAAMAEQGf/AIAAFADAAADABEAn1ADAABoAwAAAwARCJ8AAAAAAAAAAP////9NDwAAAwMAAAoDAAADABELnwoDAAARAwAAAwARCp8RAwAAGAMAAAMAEQmfGAMAAB8DAAADABEInx8DAAAmAwAAAwARB58mAwAALQMAAAMAEQafLQMAADQDAAADABEFnzQDAAA7AwAAAwARBJ87AwAAQgMAAAMAEQOfQgMAAEkDAAADABECn0kDAABQAwAAAwARAZ9QAwAAXwMAAAMAEQCfXwMAAGgDAAADABEMnwAAAAAAAAAA/////00PAACUAwAAlQMAAAcA7QIBEAEanwAAAAAAAAAA/////00PAACVAwAAlwMAAAQA7QIAn5cDAAAoBAAABADtAAOfAAAAAAAAAAD/////TQ8AAJUDAACXAwAABADtAgCflwMAANIEAAAEAO0AA58AAAAAAAAAAP////9NDwAAqQMAAKsDAAAEAO0CAZ+rAwAA0gQAAAQA7QAEnwAAAAAAAAAA/////00PAACpAwAAqwMAAAQA7QIBn6sDAAAoBAAABADtAASfAAAAAAAAAAD/////TQ8AAN4DAADiAwAABADtAgKfAAAAAAAAAAD/////TQ8AAPADAADxAwAABADtAgOfAAAAAAAAAAD/////TQ8AAL8DAADBAwAABADtAgGfwQMAAKsEAAAEAO0AB58AAAAAAAAAAP////9NDwAAvwMAAMEDAAAEAO0CAZ/BAwAAKAQAAAQA7QAHnwAAAAAAAAAA/////00PAAARBAAAEwQAAAgA7QIBEP8BGp8TBAAAKAQAAAgA7QAKEP8BGp8AAAAAAAAAAP////9NDwAAzAMAAM4DAAAIAO0CABD/ARqfzgMAACgEAAAIAO0ABhD/ARqfAAAAAAAAAAD/////TQ8AADAEAAAzBAAABADtAgCfAAAAAAAAAAD/////TQ8AAGgEAABqBAAABADtAgGfagQAAG8EAAAEAO0ACp8AAAAAAAAAAP////9NDwAAegQAAHwEAAAEAO0CAJ98BAAAggYAAAQA7QAJnwAAAAAAAAAA/////00PAACiBAAA0gQAAAMAEQGfNQUAAEkFAAAOAO0ABBHADBsRBB4RBSKfAAAAAAAAAAD/////TQ8AAJIFAADSBQAAAwARAJ87BgAAPQYAAAQA7QIBnz0GAABABgAABADtAASfAAAAAAAAAAD/////4BUAAAAAAACkAAAABADtAACfAAAAAAAAAAD/////4BUAAGIAAABkAAAACADtAgIQ/wEan2QAAACOAAAACADtAAgQ/wEanwAAAAAAAAAA/////+AVAABVAAAAVwAAAAQA7QIDn1cAAACOAAAABADtAAWfAAAAAAAAAAD/////4BUAAEkAAABLAAAACADtAgEQ/wEan0sAAACOAAAACADtAAcQ/wEanwAAAAAAAAAA/////+AVAABqAAAAbAAAAAgA7QIBEP8BGp9sAAAAjgAAAAgA7QAHEP8BGp8AAAAAAAAAAP/////gFQAAfgAAAIAAAAAIAO0CAhD/ARqfgAAAAI4AAAAIAO0ABRD/ARqfAAAAAAAAAAD/////4BUAAIYAAACHAAAABADtAgGfAAAAAAAAAAD/////4BUAAJgAAACkAAAAAwARAJ8AAAAAAAAAAP/////gFQAA7AEAAO4BAAAEAO0CAJ/uAQAA/QEAAAQA7QADnwAAAAAAAAAA/////+AVAAC6AAAAvAAAAAQA7QIBn7wAAADfAQAABADtAAWfAAAAAAAAAAD/////4BUAAP4AAAAAAQAABADtAgCfAAEAAN8BAAAEAO0ABZ8AAAAAAAAAAP/////gFQAAAAEAAFABAAAEAO0ABZ8AAAAAAAAAAP/////gFQAAGgEAACcBAAAEAO0ABp8AAAAAAAAAAP/////gFQAAGgEAAFABAAAEAO0ABp8AAAAAAAAAAP/////gFQAAJwEAAN8BAAAIAO0ABxD/ARqfAAAAAAAAAAD/////4BUAAD4BAABQAQAABADtAAifAAAAAAAAAAD/////4BUAAD4BAABlAQAABADtAAifAAAAAAAAAAD/////4BUAAFABAADfAQAACADtAAoQ/wEanwAAAAAAAAAA/////+AVAABlAQAA3wEAAAgA7QALEP8BGp8AAAAAAAAAAP/////gFQAAywEAAM0BAAAIAO0CARD/ARqfzQEAAN8BAAAIAO0ABBD/ARqfAAAAAAAAAAD/////4BUAAPQBAAAFAgAAAwARAZ9vAwAAcQMAAAQA7QIAn3EDAAB2AwAABADtAAufAAAAAAAAAAD/////4BUAABYCAAB2AwAABADtAAifAAAAAAAAAAD/////4BUAACYCAAB2AwAABADtAA2fAAAAAAAAAAD/////4BUAADECAAB2AwAABADtAA6fAAAAAAAAAAD/////4BUAADwCAAB2AwAABADtAA+fAAAAAAAAAAD/////4BUAAEcCAAB2AwAABADtABCfAAAAAAAAAAD/////4BUAAFECAAB2AwAABADtAAqfAAAAAAAAAAD/////4BUAAAkDAAALAwAABgDtAgAxHJ8LAwAAGAMAAAYA7QAFMRyfAAAAAAAAAAD/////YxkAAAAAAABXAAAABADtAAKfEwEAALgBAAAEAO0AAp8AAAAAAAAAAP////9jGQAAAAAAAEQAAAAEAO0AA58TAQAAuAEAAAQA7QADnwAAAAAAAAAA/////2MZAAAAAAAARAAAAAQA7QAEnxMBAAC4AQAABADtAASfAAAAAAAAAAD/////YxkAAAAAAADeAgAABADtAAafAAAAAAAAAAD/////YxkAAAAAAADeAgAABADtAAWfAAAAAAAAAAD/////YxkAACMAAABXAAAAAwARAJ/HAAAAyQAAAAQA7QIBn8kAAADMAAAABADtAASfAAAAAAAAAAD/////YxkAAFIBAABUAQAACADtAgEQ/wEan1QBAABiAQAACADtAAkQ/wEanwAAAAAAAAAA/////2MZAAA7AQAAPQEAAAgA7QIAEP8BGp89AQAAYgEAAAgA7QAKEP8BGp8AAAAAAAAAAP////9jGQAAhQEAALgBAAADABEAnwAAAAAAAAAA/////2MZAACFAQAAuAEAAAMAEQCfxQIAAMcCAAAEAO0CAJ/HAgAA1gIAAAQA7QAJnwAAAAAAAAAA/////2MZAADBAQAAwwEAAAQA7QIAn8MBAACqAgAABADtAA6fAAAAAAAAAAD/////YxkAAMYBAADIAQAABADtAgCfyAEAAKoCAAAEAO0ACp8AAAAAAAAAAP////9jGQAADwIAABICAAAEAO0AD58AAAAAAAAAAP////9jGQAAIQIAAFwCAAAEAO0AEJ8AAAAAAAAAAP////9jGQAAVwIAAFkCAAAEAO0CAZ9ZAgAAqgIAAAQA7QAKnwAAAAAAAAAA/////2MZAACYAgAAmgIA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AGMAAABlAAAAJgIAACgCAADPAgAA0QIAAAUFAAAHBQAANggAADcIAAB4CAAAeggAAEsPAABNDwAA3hUAAOAVAABhGQAAYxkAALweAAAAAAAAAAAAAACzCAouZGVidWdfc3RycGFyaXR5AHBlcm1JbmRleABpZHgAbnUAbmV4dABvdXQAdHdpc3QAcHJ1bmVTbGljZVR3aXN0AGVudW1CZXN0AHNydAB1bnNpZ25lZCBzaG9ydAByb290AGludABjbnQAbGltaXQAbWF4TGltaXQAYmVzdExpbWl0AG9mZnNldABzdGF0ZV9yZXNldABidWRnZXQAdWludDhfdAB1aW50MTZfdABpbnQzMl90AG5zAHAyZGZzAG91dF9tb3ZlcwBsb2FkX21vdmVzAG91dE1vdmVzAHN0YXRlcwBub2RlcwBsYXN0Tm9kZXMAZGVidWdfY29vcmRzAGN1YmllX2VwX3B0cgBtb3ZlX3B0cgB0YWJsZV9wdHIAY3ViaWVfcHRyAGFycgBmcgBucGFyAHVuc2lnbmVkIGNoYXIAYmVzdFNlcQBuc3AAZmxpcABwcnVuZVR3aXN0RmxpcABwcnVuZVNsaWNlRmxpcABuZXAAbmNwAGxlbgBiZXN0TGVuAHAyZm91bmRMZW4AcGVybQB1cnVsAHBoYXNlMk9wdGltYWwAQ25rAHN0YWNrAGoAbWkAY2kAY2FuZE1pAGRlcHRoAHAycGF0aABjaABudXJmAG5mAG51cmRmAHViZGYAbW92ZQB0d2lzdE1vdmUAZmxpcE1vdmUAdXJmTW92ZQBzbGljZU1vdmUAU3RhdGUAZW51bWVyYXRlAG1vdmVTdG9yZQB3YXNfZG9uZQBsYXN0RG9uZQBleHBhbmRGcmFtZQBjb29yZFRyaXBsZQBkb3VibGUAc2xpY2UAZmFjZQBwcmV2RmFjZQBwMmZvdW5kAHN0YXJ0ZWQAaW5pdGVkAG5vZGVzX3VzZWQAbmMAc29sdmVyMi5jAGxiAGJiAGNhbmRMYgBhAF9fQVJSQVlfU0laRV9UWVBFX18AY2FuZFUAY2FuZFQAY2FuZFMAUDJNT1ZFUwBjYW5kUABjb29yZFNQAG1vdmVFUABjdWJpZUVQAG1vdmVDUABjdWJpZUNQAGNhbmRNAGNhbmRGAGNvb3JkVVJGAG1lcmdlVVJ0b0RGAEcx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kAU5WAVEkAVJWAVUggVZWAVkWAUDBgN6kAUcBnQFFSAFA1gDlX9KBRUGA/MAZgUDBiADjX8uBRUGA/QAAkcBBQ0GyAUTBq0FIVkFKwaQBTVYBT9YBUuQBQkgA4p/ZgUVBgPzAGYFHAYCIxIFFSAFA7oDjX+sBQEGA/kAIAIPAAEBAO8BBG5hbWUADQxzb2x2ZXIyLndhc20BuAEQAAl0YWJsZV9wdHIBCW91dF9tb3ZlcwIJY3ViaWVfcHRyAwxjdWJpZV9lcF9wdHIECm5vZGVzX3VzZWQFCHdhc19kb25lBghtb3ZlX3B0cgcKbG9hZF9tb3ZlcwgMZGVidWdfY29vcmRzCQhjb29yZFVSRgoLY29vcmRUcmlwbGULC3N0YXRlX3Jlc2V0DAllbnVtZXJhdGUNCXByb2Nlc3NHMQ4LZXhwYW5kRnJhbWUPBXAyZGZzBxIBAA9fX3N0YWNrX3BvaW50ZXIJCgEABy5yb2RhdGEAiQEJcHJvZHVjZXJzAghsYW5ndWFnZQEDQzExAAxwcm9jZXNzZWQtYnkBBWNsYW5nWjE4LjEuNiAoaHR0cHM6Ly9naXRodWIuY29tL3ppZ2xhbmcvemlnLWJvb3RzdHJhcCA5OGJjNmJmNGZjNDAwOTg4OGQzMzk0MWRhZjZiNjAwZDIwYTQyYTU2KQAsD3RhcmdldF9mZWF0dXJlcwIrD211dGFibGUtZ2xvYmFscysIc2lnbi1leHQ=';
async function initWasm() {
  let bytes = null;
  if (!WASM_B64.startsWith('__')) {
    bytes = Buffer.from(WASM_B64, 'base64');
  } else {
    try {
      const { readFileSync: rf } = await import('node:fs');
      const { fileURLToPath } = await import('node:url');
      const { dirname, join: jn } = await import('node:path');
      bytes = rf(jn(dirname(fileURLToPath(import.meta.url)), 'solver2.wasm'));
    } catch { return null; }
  }
  try {
    const { instance } = await WebAssembly.instantiate(bytes, {});
    const ex = instance.exports;
    const mem = ex.memory;
    const mt = [twistMove, flipMove, sliceMove, urfMove, urdfMove2, spMove2, mergeURtoDF];
    mt.forEach((t, i) => new Uint16Array(mem.buffer, ex.table_ptr(i), t.length).set(t));
    [pruneSliceTwist, pruneSliceFlip, pruneTwistFlip, pruneP1, pruneP2].forEach((t, i) => new Uint8Array(mem.buffer, ex.table_ptr(7 + i), t.length).set(t));
    const store = new Int32Array(mem.buffer, ex.move_ptr(), 18 * 20);
    for (let m = 0; m < 18; m++) {
      const c = applyMoves(newCube(), [m]);
      store.set(c.cp, m * 20);
      store.set(c.ep, m * 20 + 8);
    }
    ex.load_moves();
    return ex;
  } catch { return null; }
}

async function solveAll(cubies) {
  const variants = buildVariants();
  const ex = await initWasm();
  if (ex) {
    try { return solveAllWasm(ex, cubies, variants); } catch { /* fall through */ }
  }
  return solveAllJS(cubies, variants);
}

function solveAllWasm(ex, cubies, variants) {
  const mem = ex.memory;
  const states = cubies.map((cubie, ci) => ({
    cubie, moves: null, len: Infinity, done: false,
    vCubies: variants.map(v => variantCubie(cubie, v)),
    vCoords: variants.map(v => variantCoords(cubie, v)),
    spent: new Array(variants.length).fill(0),
    exhausted: new Array(variants.length).fill(false),
    inited: new Array(variants.length).fill(false),
  }));
  let used = 0;
  const runSlice = (st, ci, vi, budget) => {
    const idx = ci * 12 + vi;
    if (!st.inited[vi]) {
      new Int32Array(mem.buffer, ex.cubie_ptr(), 8).set(st.vCubies[vi].cp);
      new Int32Array(mem.buffer, ex.cubie_ep_ptr(), 12).set(st.vCubies[vi].ep);
      ex.state_reset(idx);
      st.inited[vi] = true;
    }
    const vc = st.vCoords[vi];
    const len = ex.enumerate(idx, vc.twist, vc.flip, vc.slice, vc.urf, vc.parity, st.moves ? st.len : 99, budget);
    const n = ex.nodes_used();
    used += n;
    st.spent[vi] += n;
    if (ex.was_done() === 1) st.exhausted[vi] = true;
    if (len > 0) {
      const mv = Array.from(new Int32Array(mem.buffer, ex.out_moves(), len));
      const orig = simplify(variantToOriginal(mv, variants[vi]), st.cubie);
      if (orig.length < st.len && isSolvedCubie(applyMoves(st.cubie, orig))) {
        st.moves = orig; st.len = orig.length;
      }
    }
  };
  states.forEach((st, ci) => {
    if (isSolvedCubie(st.cubie)) { st.moves = []; st.len = 0; st.done = true; return; }
    runSlice(st, ci, 1, 2000000);
  });
  states.forEach((st, ci) => {
    if (st.moves) return;
    for (let vi = 0; vi < variants.length && !st.moves; vi++) runSlice(st, ci, vi, 30000000);
  });
  const pickVariant = st => {
    let vi = -1, viSpent = Infinity;
    for (let i = 0; i < variants.length; i++) {
      if (st.exhausted[i]) continue;
      const better = st.spent[i] < viSpent || (st.spent[i] === viSpent && vi >= 0 && i % 2 === 1 && vi % 2 === 0);
      if (better) { viSpent = st.spent[i]; vi = i; }
    }
    return vi;
  };
  // Phase A: cheap-win sweeps — small slices across every cube/variant
  // until a full sweep yields no improvement (or 45% of budget spent).
  let improved = true;
  while (improved && used < GLOBAL_BUDGET * 0.45) {
    improved = false;
    states.forEach((st, ci) => {
      if (st.done || !st.moves || st.len <= 14) return;
      const before = st.len;
      const vi = pickVariant(st);
      if (vi < 0) { st.done = true; return; }
      runSlice(st, ci, vi, Math.min(2000000, GLOBAL_BUDGET - used));
      if (st.len < before) improved = true;
    });
  }
  // Phase B: longest-first with escalating slices per cube.
  const levels = states.map(() => 0);
  while (used < GLOBAL_BUDGET) {
    let best = null, bestCi = -1;
    states.forEach((st, ci) => {
      if (st.done || !st.moves || st.len <= 14) return;
      if (!best || st.len > best.len || (st.len === best.len && levels[ci] < levels[bestCi])) { best = st; bestCi = ci; }
    });
    if (!best) break;
    const vi = pickVariant(best);
    if (vi < 0) { best.done = true; continue; }
    const slice = Math.min(4000000 * (2 ** Math.min(levels[bestCi], 4)), GLOBAL_BUDGET - used);
    const before = best.len;
    runSlice(best, bestCi, vi, slice);
    if (best.len < before) levels[bestCi] = 0; else levels[bestCi]++;
  }
  void used;
  return states.map(st => st.moves || []);
}

function solveAllJS(cubies, variants) {
  const states = cubies.map(cubie => ({
    cubie, moves: null, len: Infinity,
    vCoords: variants.map(v => variantCoords(cubie, v)),
    exhausted: new Map(), chunks: new Map(), nextD1: new Map(), done: false,
  }));
  let used = 0;
  for (const st of states) {
    if (isSolvedCubie(st.cubie)) { st.moves = []; st.len = 0; st.done = true; continue; }
    const r = firstSolution(st.vCoords[1], 2000000);
    used += r.nodes;
    st.nextD1.set(1, r.nextD1);
    if (r.moves) {
      st.moves = simplify(variantToOriginal(r.moves, variants[1]), st.cubie);
      st.len = st.moves.length;
    }
  }
  // fallback for any cube without a first solution: bigger budget, other variants
  for (const st of states) {
    if (st.moves) continue;
    for (let vi = 0; vi < variants.length && !st.moves; vi++) {
      const r = firstSolution(st.vCoords[vi], 60000000);
      used += r.nodes;
      if (r.moves) { st.moves = simplify(variantToOriginal(r.moves, variants[vi]), st.cubie); st.len = st.moves.length; }
    }
  }
  while (used < GLOBAL_BUDGET) {
    // longest cube first: cheap wins (21->20) before expensive ones (20->19)
    let best = null;
    for (const st of states) {
      if (st.done || !st.moves || st.len <= 14) continue;
      if (!best || st.len > best.len || (st.len === best.len && expectedGain(st.len) > expectedGain(best.len))) best = st;
    }
    if (!best) break;
    // least-tried variant first (inverse variants before normal ones):
    // easy variants find improvements before budget sinks into hard ones
    let vi = -1, viLevel = Infinity;
    for (let i = 0; i < variants.length; i++) {
      const exB = best.exhausted.get(i);
      if (exB !== undefined && exB >= best.len) continue;
      const lvl = best.chunks.get(i) || 0;
      const better = lvl < viLevel || (lvl === viLevel && vi >= 0 && i % 2 === 1 && vi % 2 === 0);
      if (better) { viLevel = lvl; vi = i; }
    }
    if (vi < 0) { best.done = true; continue; }
    const chunk = Math.min(CHUNK0 * (3 ** Math.min(viLevel, 3)), GLOBAL_BUDGET - used);
    const r = enumerateAttempt(best.vCoords[vi], best.len, chunk, best.nextD1.get(vi) || 0);
    used += r.nodes;
    best.nextD1.set(vi, r.nextD1);
    if (r.moves) {
      const orig = simplify(variantToOriginal(r.moves, variants[vi]), best.cubie);
      if (orig.length < best.len && isSolvedCubie(applyMoves(best.cubie, orig))) {
        best.moves = orig; best.len = orig.length;
        best.chunks.set(vi, 0);
      }
    } else if (r.aborted) {
      best.chunks.set(vi, viLevel + 1);
    } else {
      best.exhausted.set(vi, best.len);
    }
  }
  void used;
  return states.map(st => st.moves || []);
}

async function main() {
  const inDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inDir).filter(d => {
    try { readFileSync(join(inDir, d, 'cube.txt'), 'utf8'); return true; } catch { return false; }
  }).sort();
  const cubies = ids.map(id => parseFacelets(readFileSync(join(inDir, id, 'cube.txt'), 'utf8').trim()));
  buildTables();
  const solutions = await solveAll(cubies);
  ids.forEach((id, i) => {
    mkdirSync(join(outDir, id), { recursive: true });
    writeFileSync(join(outDir, id, 'solution.txt'), solutions[i].map(moveName).join(' ') + '\n');
  });
}
if (!process.env.RUBIKS_LIB) main();
export { buildTables, parseFacelets, coordsOf, firstSolution, enumerateAttempt, buildVariants, variantCoords, variantCubie, variantToOriginal, applyMoves, isSolvedCubie, lb1, lb2, phase2Search, S, simplify, twistMove, flipMove, sliceMove, sp11880Move, urfMove, urulMove, ubdfMove, urdfMove2, spMove2, mergeURtoDF, P2MOVES, G1_SLICE, mul, invCube, newCube };
