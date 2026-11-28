// solve.js — a fast drop-in for makefun-diff 1.0.0.
//
// The patch format (competition rules): a text is cut after every '\n' (\r stays part of
// the line); a last line with no '\n' is a line too. The edit script is the greedy Myers
// search over the common-prefix/suffix-trimmed middle, deletion preferred on ties, snakes
// followed as far as they go. Hunks carry up to 3 context lines and merge when at most 6
// kept lines apart; a line with no trailing newline is written with one and followed by a
// '%' line. The header is: makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I
//
// Speed: lines are interned to small integer ids (so the search compares ints, not
// strings), the Myers V arrays live in one flat Int32Array (depth d starts at offset
// d*d, diagonal k at d*d + k + d), and the hot loop allocates nothing per step.

const CONTEXT = 3; // kept lines shown before/after a change run
const MERGE_GAP = 6; // kept lines between two runs that still share a hunk

// Op codes in the edit script.
const KEEP = 0;
const DEL = 1;
const INS = 2;

// Scratch buffers, reused across run() calls. They only ever hold working data;
// nothing in them leaks into an answer, so answers stay a pure function of input.
let trace = new Int32Array(1 << 20);
let revOps = new Uint8Array(1 << 16);

/** How many lines a text holds (a trailing '\n' ends the last line, it is not one). */
function countLines(text) {
  if (text === '') return 0;
  let n = 0;
  let i = -1;
  while ((i = text.indexOf('\n', i + 1)) !== -1) n++;
  return n + (text.charCodeAt(text.length - 1) === 10 ? 0 : 1);
}

/** Cut a text into lines, each keeping its trailing '\n' except a bare last line. */
function splitLines(text) {
  if (text === '') return [];
  const parts = text.split('\n');
  const last = parts.length - 1;
  const lines = new Array(last + 1);
  for (let i = 0; i < last; i++) lines[i] = parts[i] + '\n';
  if (parts[last] !== '') {
    lines[last] = parts[last];
    return lines;
  }
  lines.length = last;
  return lines;
}

/**
 * Greedy Myers forward search over the middle region (a, b: interned line ids).
 * Returns the edit distance D. The trace is left in the module-level `trace`:
 * depth d occupies trace[d*d .. d*d + 2d], diagonal k at trace[d*d + k + d].
 * On ties the deletion (right move) wins, matching the spec.
 */
function myers(a, b, n, m) {
  let v = trace;
  // The end (n, m) sits on diagonal kf = n - m; it is reached at a depth iff
  // that diagonal's furthest x got to n. So the termination check is once per
  // depth, after all its diagonals, never inside the hot loop (the trace of the
  // terminating depth is never read back, so finishing the depth is harmless).
  const kf = n - m;
  // Depth 0: the opening snake from (0, 0).
  let x = 0;
  let y = 0;
  while (x < n && y < m && a[x] === b[y]) {
    x++;
    y++;
  }
  v[0] = x;
  if (x >= n && y >= m) return 0;
  for (let d = 1; ; d++) {
    const base = d * d;
    const need = base + 2 * d + 1;
    if (need > v.length) {
      let cap = v.length;
      while (cap < need) cap *= 2;
      const grown = new Int32Array(cap);
      grown.set(v);
      trace = v = grown;
    }
    const basePrev = base - 2 * d + 1; // (d - 1) * (d - 1)
    // k = -d: only the down move (insertion), from V[-d + 1] = v[basePrev].
    x = v[basePrev];
    y = x + d;
    while (x < n && y < m && a[x] === b[y]) {
      x++;
      y++;
    }
    v[base] = x;
    // Middle diagonals: k runs -d + 2 .. d - 2. pi tracks the index of V[k + 1]
    // at depth d - 1, so V[k - 1] is at pi - 2; vi tracks the write index.
    // The next diagonal's V[k - 1] is this one's V[k + 1], so xDown is carried
    // forward and each step reads the V array once instead of twice.
    let pi = basePrev + 2;
    let vi = base + 2;
    let xDown = v[pi];
    let xRight = v[pi - 2] + 1;
    for (let k = -d + 2; k <= d - 2; k += 2, pi += 2, vi += 2) {
      x = xRight >= xDown ? xRight : xDown; // tie -> deletion
      y = x - k;
      while (x < n && y < m && a[x] === b[y]) {
        x++;
        y++;
      }
      v[vi] = x;
      xRight = xDown + 1;
      xDown = v[pi + 2];
    }
    // k = d: only the right move (deletion), from V[d - 1] = v[basePrev + 2d - 2].
    x = v[basePrev + 2 * d - 2] + 1;
    y = x - d;
    while (x < n && y < m && a[x] === b[y]) {
      x++;
      y++;
    }
    v[base + 2 * d] = x;
    if (kf >= -d && kf <= d && v[base + kf + d] >= n) return d;
  }
}

/**
 * Walk the trace back from (n, m) and write the middle region's edit script
 * (KEEP/DEL/INS) into ops at opsOff, in forward order. Returns its length.
 */
function backtrack(n, m, d, ops, opsOff) {
  const v = trace;
  if (revOps.length < n + m) revOps = new Uint8Array(n + m);
  let x = n;
  let y = m;
  let r = 0;
  while (d > 0) {
    const basePrev = (d - 1) * (d - 1);
    const k = x - y;
    let prevK;
    if (k === -d) prevK = k + 1;
    else if (k === d) prevK = k - 1;
    // The move into (x, y) was a deletion iff V[k - 1] + 1 >= V[k + 1] — the
    // same comparison as the forward search, tie -> deletion. (Comparing the
    // raw V values would be off by one and prefer the insertion instead.)
    else prevK = v[basePrev + k + d - 2] + 1 < v[basePrev + k + d] ? k + 1 : k - 1;
    const prevX = v[basePrev + prevK + d - 1];
    const prevY = prevX - prevK;
    while (x > prevX && y > prevY) {
      revOps[r++] = KEEP;
      x--;
      y--;
    }
    if (x === prevX) {
      revOps[r++] = INS;
      y--;
    } else {
      revOps[r++] = DEL;
      x--;
    }
    d--;
  }
  // The opening snake at depth 0.
  while (x > 0 && y > 0) {
    revOps[r++] = KEEP;
    x--;
    y--;
  }
  for (let i = 0; i < r; i++) ops[opsOff + i] = revOps[r - 1 - i];
  return r;
}

/**
 * Render the patch for the full op script. ops holds KEEP/DEL/INS for the whole
 * text (prefix keeps, middle script, suffix keeps); opsLen is its used length.
 */
function formatPatch(oldLines, newLines, ops, opsLen) {
  const N = oldLines.length;
  const M = newLines.length;
  // Change runs (maximal runs of non-keep ops) and the deleted/inserted totals.
  const runs = [];
  let deleted = 0;
  let inserted = 0;
  let i = 0;
  while (i < opsLen) {
    if (ops[i] === KEEP) {
      i++;
      continue;
    }
    const s = i;
    while (i < opsLen && ops[i] !== KEEP) {
      if (ops[i] === DEL) deleted++;
      else inserted++;
      i++;
    }
    runs.push(s, i);
  }
  // Group runs into hunks: runs at most MERGE_GAP kept lines apart share one.
  const hunks = [];
  for (let r = 0; r < runs.length; r += 2) {
    const s = runs[r];
    const e = runs[r + 1];
    const hs = s - CONTEXT < 0 ? 0 : s - CONTEXT;
    const he = e + CONTEXT > opsLen ? opsLen : e + CONTEXT;
    if (hunks.length > 0 && s - runs[r - 1] <= MERGE_GAP) hunks[hunks.length - 1] = he;
    else hunks.push(hs, he);
  }
  const out = [
    `makefun-diff/1 old=${N} new=${M} hunks=${hunks.length / 2} deleted=${deleted} inserted=${inserted}\n`,
  ];
  if (hunks.length === 0) return out[0];
  const oldBare = N > 0 && oldLines[N - 1].charCodeAt(oldLines[N - 1].length - 1) !== 10;
  const newBare = M > 0 && newLines[M - 1].charCodeAt(newLines[M - 1].length - 1) !== 10;
  let oldPos = 0;
  let newPos = 0;
  let hi = 0;
  let hb = null;
  let hOldStart = 0;
  let hNewStart = 0;
  let hOl = 0;
  let hNl = 0;
  for (let oi = 0; oi < opsLen; oi++) {
    if (hb === null && hi < hunks.length && oi === hunks[hi]) {
      hb = [];
      hOldStart = oldPos;
      hNewStart = newPos;
      hOl = 0;
      hNl = 0;
    }
    const op = ops[oi];
    if (op === KEEP) {
      if (hb !== null) {
        hb.push('=', oldLines[oldPos]);
        if (oldBare && oldPos === N - 1) hb.push('\n%\n');
        hOl++;
        hNl++;
      }
      oldPos++;
      newPos++;
    } else {
      // A run of changes: list its deletions before its insertions.
      let e = oi;
      while (e < opsLen && ops[e] !== KEEP) e++;
      if (hb !== null) {
        for (let j = oi; j < e; j++) {
          if (ops[j] === DEL) {
            hb.push('-', oldLines[oldPos]);
            if (oldBare && oldPos === N - 1) hb.push('\n%\n');
            hOl++;
            oldPos++;
          }
        }
        for (let j = oi; j < e; j++) {
          if (ops[j] === INS) {
            hb.push('+', newLines[newPos]);
            if (newBare && newPos === M - 1) hb.push('\n%\n');
            hNl++;
            newPos++;
          }
        }
      } else {
        // Outside a hunk (a run is always inside one); keep positions right.
        for (let j = oi; j < e; j++) {
          if (ops[j] === DEL) oldPos++;
          else newPos++;
        }
      }
      oi = e - 1;
    }
    if (hb !== null && oi + 1 === hunks[hi + 1]) {
      out.push(`@ ${hOldStart + 1} ${hOl} ${hNewStart + 1} ${hNl}\n`);
      for (let k = 0; k < hb.length; k++) out.push(hb[k]);
      hb = null;
      hi += 2;
    }
  }
  return out.join('');
}

/** The patch of { old, new } exactly as makefun-diff 1.0.0 returns it. */
export function run(input) {
  const oldText = input.old;
  const newText = input.new;
  if (oldText === newText) {
    const n = countLines(oldText);
    return `makefun-diff/1 old=${n} new=${n} hunks=0 deleted=0 inserted=0\n`;
  }
  const oldLines = splitLines(oldText);
  const newLines = splitLines(newText);
  const N = oldLines.length;
  const M = newLines.length;
  // Intern every distinct line to a small integer id, shared across both texts.
  const ids = new Map();
  let nextId = 0;
  const a = new Int32Array(N);
  for (let i = 0; i < N; i++) {
    const line = oldLines[i];
    let id = ids.get(line);
    if (id === undefined) {
      id = nextId++;
      ids.set(line, id);
    }
    a[i] = id;
  }
  const b = new Int32Array(M);
  for (let j = 0; j < M; j++) {
    const line = newLines[j];
    let id = ids.get(line);
    if (id === undefined) {
      id = nextId++;
      ids.set(line, id);
    }
    b[j] = id;
  }
  // Trim the common prefix and suffix; Myers only sees the middle.
  let p = 0;
  const minNM = N < M ? N : M;
  while (p < minNM && a[p] === b[p]) p++;
  let na = N;
  let nb = M;
  while (na > p && nb > p && a[na - 1] === b[nb - 1]) {
    na--;
    nb--;
  }
  const n2 = na - p;
  const m2 = nb - p;
  const suffixKeeps = N - na; // == M - nb
  // The op script: prefix keeps, the middle script, suffix keeps.
  const ops = new Uint8Array(p + n2 + m2 + suffixKeeps);
  let opsLen;
  if (n2 === 0 && m2 === 0) {
    // Identical line for line (unreachable when the strings differ, kept safe).
    return `makefun-diff/1 old=${N} new=${M} hunks=0 deleted=0 inserted=0\n`;
  } else if (n2 === 0) {
    ops.fill(INS, p, p + m2);
    opsLen = p + m2 + suffixKeeps;
  } else if (m2 === 0) {
    ops.fill(DEL, p, p + n2);
    opsLen = p + n2 + suffixKeeps;
  } else {
    const D = myers(a.subarray(p, na), b.subarray(p, nb), n2, m2);
    const middleLen = backtrack(n2, m2, D, ops, p);
    opsLen = p + middleLen + suffixKeeps;
  }
  return formatPatch(oldLines, newLines, ops, opsLen);
}
