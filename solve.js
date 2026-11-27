// diff-speed: a faster drop-in for makefun-diff 1.0.0, written fresh for this entry.
// Same answers, same rule (see the competition's description):
//  lines are cut after every "\n"; common prefix then common suffix are kept;
//  between them Myers's greedy search, deletion winning a tie, no edge pruning,
//  snakes followed as far as they go; patch format makefun-diff/1 with 3 lines
//  of context and hunks merged when at most 6 kept lines apart.
// Speed comes from interning lines to integers (comparisons become int
// compares), typed-array V rows instead of jsdiff's path objects, and a
// backtrack over the stored V rows instead of linked path histories.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = '=';
const DELETE = '-';
const INSERT = '+';

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(parts[i] + '\n');
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

/**
 * The edit runs of trimmed integer line arrays a (len n) into b (len m):
 * [{kind, count}] in order, with the reference's exact path choice.
 * kind is KEEP / DELETE / INSERT.
 */
function editRuns(a, b) {
  const n = a.length;
  const m = b.length;
  if (n === 0 && m === 0) return [];
  // V[d] is an Int32Array of length 2d+1, index k+d: the old-lines consumed
  // (x) after d edits and the snake on diagonal k, stored as x+1 (0 = no path).
  const vs = [];
  let dFinal = -1;
  let kFinal = 0;
  // d = 0: the snake from (0, 0).
  {
    let x = 0;
    const lim = n < m ? n : m;
    while (x < lim && a[x] === b[x]) x++;
    const v0 = new Int32Array(1);
    v0[0] = x + 1;
    vs.push(v0);
    if (x === n && x === m) { dFinal = 0; kFinal = 0; }
  }
  for (let d = 1; dFinal < 0; d++) {
    const prev = vs[d - 1];
    const cur = new Int32Array(2 * d + 1);
    for (let k = -d, j = 0; k <= d; k += 2, j += 2) {
      // Deletion candidate: from diagonal k-1 of d-1, one old line further.
      // Insertion candidate: from diagonal k+1 of d-1, same old position.
      // Out-of-range reads give undefined, and `| 0` turns that into 0 (no path).
      const sDel = prev[j - 2] | 0;
      const xDel = sDel - 1;
      const canDel = sDel !== 0 && xDel < n;
      const sIns = prev[j] | 0;
      const xIns = sIns - 1;
      const canIns = sIns !== 0 && xIns - k - 1 < m;
      if (!canDel && !canIns) continue;
      // Further into the old text wins; a tie goes to the deletion.
      let x;
      if (canDel && (!canIns || xDel + 1 >= xIns)) x = xDel + 1;
      else x = xIns;
      let y = x - k;
      const lim = n - x < m - y ? n - x : m - y;
      let r = 0;
      while (r < lim && a[x + r] === b[y + r]) r++;
      x += r;
      y += r;
      cur[j] = x + 1;
      if (x === n && y === m) { dFinal = d; kFinal = k; break; }
    }
    vs.push(cur);
  }
  // Backtrack from (dFinal, kFinal) to (0, 0), collecting segments in reverse.
  const segs = []; // [kind, count], reversed order
  let d = dFinal;
  let k = kFinal;
  let x = vs[d][k + d] - 1;
  let y = x - k;
  while (d > 0) {
    const prev = vs[d - 1];
    const j = k + d;
    const sDel = prev[j - 2] | 0;
    const xDelPrev = sDel - 1;
    const canDel = sDel !== 0 && xDelPrev < n;
    const sIns = prev[j] | 0;
    const xInsPrev = sIns - 1;
    const canIns = sIns !== 0 && xInsPrev - k - 1 < m;
    const isDel = canDel && (!canIns || xDelPrev + 1 >= xInsPrev);
    // Point just after the edit step (before this diagonal's snake).
    const xEdit = isDel ? xDelPrev + 1 : xInsPrev;
    const snake = x - xEdit;
    if (snake > 0) segs.push([KEEP, snake]);
    segs.push([isDel ? DELETE : INSERT, 1]);
    if (isDel) { k = k - 1; x = xDelPrev; }
    else { k = k + 1; x = xInsPrev; }
    y = x - k;
    d--;
  }
  if (x > 0) segs.push([KEEP, x]);
  segs.reverse();
  // Merge consecutive runs of one kind.
  const runs = [];
  for (const [kind, count] of segs) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff's answer for one case's input { old, new }. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  // Intern lines to integers; both texts share the table so equal lines share an id.
  const ids = new Map();
  let nextId = 0;
  const idOf = (s) => {
    let id = ids.get(s);
    if (id === undefined) { id = nextId++; ids.set(s, id); }
    return id;
  };
  const A = new Int32Array(n);
  const B = new Int32Array(m);
  for (let i = 0; i < n; i++) A[i] = idOf(a[i]);
  for (let i = 0; i < m; i++) B[i] = idOf(b[i]);
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...editRuns(A.subarray(prefix, n - suffix), B.subarray(prefix, m - suffix)));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) { o += r.count; p += r.count; continue; }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) { c.dels += r.count; o += r.count; deleted += r.count; }
    else { c.ins += r.count; p += r.count; inserted += r.count; }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [FORMAT + ' old=' + n + ' new=' + m + ' hunks=' + hunks.length + ' deleted=' + deleted + ' inserted=' + inserted + '\n'];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push('@ ' + (oldStart + 1) + ' ' + (oldEnd - oldStart) + ' ' + (newStart + 1) + ' ' + (newEnd - newStart) + '\n');
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(KEEP, a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, a[at]));
  }
  return out.join('');
}
