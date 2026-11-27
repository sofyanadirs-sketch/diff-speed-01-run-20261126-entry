// Fast drop-in for makefun-diff 1.0.0.
//
// Written from scratch for this bounty: it returns exactly the patch
// makefun-diff 1.0.0 returns for every { old, new }, but it gets there
// without the reference's per-step path objects.
//
// The rule it implements (the reference's header states it): a text is cut
// after every "\n" (a "\r" is part of its line) and a last line with no "\n"
// is a line too; two lines are equal only when they are the same code
// units, newline or its absence included. The common prefix of lines is
// kept, then the common suffix of the lines left. Between them Myers's
// greedy search runs from the first lines: on each diagonal it keeps the
// path reaching furthest into the old text and, when a deletion and an
// insertion reach the same point, the deletion's; it never moves past
// either text's end, prunes no edge diagonal, and follows every run of
// lines equal in both as far as it goes. The first path to reach both ends
// is the script. The patch then lists each run of changes with its
// deletions before its insertions, up to 3 kept lines before and after,
// two runs at most 6 kept lines apart sharing a hunk.
//
// How this file is faster than the reference:
//
//   * Lines are interned once per case: every distinct line gets a small
//     integer id, so the whole search compares integers in typed arrays
//     instead of strings. The id carries one extra bit for whether the
//     line ends in "\n": the same text with and without its newline are
//     different lines, and only a text's last line can lack one. No line
//     string is ever rebuilt: the split parts are interned and emitted
//     as they are.
//   * The search keeps its V table in one flat Int32Array (one row per
//     edit distance, triangular layout), with -1 marking a diagonal the
//     search never reached. No object is allocated inside the search.
//     The inner loop walks diagonals by their row index j (k = 2j - d),
//     so the two candidates it reads are the previous row's j - 1 and j.
//   * The edit script is recovered by walking the stored V rows back from
//     the end, replaying the same candidate rules and tie-break, so the
//     script it recovers is the one the forward search found.
//   * The patch is built only over the hunks; the long kept stretches
//     between them are never touched.
//
// Nothing is cached from one case to the next: every map, array and table
// is built fresh inside run() and dropped when it returns. The output is
// a pure function of the input, so two runs write the same bytes.

/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/**
 * One case's two texts, cut into lines and interned.
 *
 * A text is cut after every "\n"; a last line with no "\n" is a line too
 * and the empty text has no lines. Each part is interned through one Map
 * shared by both texts, so the same line in both texts gets the same id;
 * the id's low bit says whether the line ends in "\n" (0) or not (1).
 * The parts themselves are kept as the line strings: a line is written
 * with its "\n" added back, or with "\n%\n" when it had none.
 */
function internLines(oldText, newText) {
  const ids = new Map();
  let nextBase = 0;
  const intern = (part, bare) => {
    let base = ids.get(part);
    if (base === undefined) {
      base = nextBase++;
      ids.set(part, base);
    }
    return (base << 1) | (bare ? 1 : 0);
  };

  const cut = (text) => {
    const parts = text.split('\n');
    const last = parts.length - 1;
    const lines = new Array(last + 1);
    const lineIds = new Int32Array(last + 1);
    let count = 0;
    for (let i = 0; i < last; i++) {
      lines[count] = parts[i];
      lineIds[count] = intern(parts[i], false);
      count++;
    }
    let bare = false;
    if (parts[last] !== '') {
      lines[count] = parts[last];
      lineIds[count] = intern(parts[last], true);
      count++;
      bare = true;
    }
    lines.length = count;
    return { lines: lines, ids: lineIds.subarray(0, count), bare: bare };
  };

  return { old: cut(oldText), new: cut(newText), vocab: nextBase };
}

/** A V table grown to hold at least `need` entries, new slots at -1. */
function growV(V, need) {
  let next = V.length;
  while (next < need) next *= 2;
  const grown = new Int32Array(next);
  grown.fill(-1);
  grown.set(V);
  return grown;
}

/**
 * An upper bound on the edit distance of the middle slices a[0..n) into
 * b[0..m): (n - L) + (m - L), where L is the length of a common
 * subsequence this function builds. Any common subsequence gives a valid
 * edit script (delete the unmatched old lines, insert the unmatched new
 * ones), so the bound is never below the true distance — and the banded
 * search below falls back to the full search if the band ever runs dry,
 * so even a wrong bound can only cost time, never correctness.
 *
 * The subsequence: lines that occur exactly once in each slice are
 * anchors; their longest increasing subsequence (by new position) is a
 * set of anchors that do not cross, and between consecutive anchors a
 * plain greedy match fills in the rest. The anchors pin the alignment
 * past the moved blocks that defeat a plain greedy match.
 */
function upperBound(a, b, n, m, vocab) {
  const countA = new Int32Array(vocab);
  const countB = new Int32Array(vocab);
  for (let i = 0; i < n; i++) countA[a[i] >> 1]++;
  for (let j = 0; j < m; j++) countB[b[j] >> 1]++;
  const posB = new Int32Array(vocab);
  posB.fill(-1);
  for (let j = 0; j < m; j++) {
    const base = b[j] >> 1;
    if (countB[base] === 1) posB[base] = j;
  }
  const aPos = [];
  const bPos = [];
  for (let i = 0; i < n; i++) {
    const base = a[i] >> 1;
    if (countA[base] === 1 && countB[base] === 1) {
      aPos.push(i);
      bPos.push(posB[base]);
    }
  }
  // Longest increasing subsequence of bPos, with reconstruction.
  const u = bPos.length;
  const tails = [];
  const tailIdx = [];
  const prev = new Int32Array(u).fill(-1);
  for (let i = 0; i < u; i++) {
    const v = bPos[i];
    let lo = 0;
    let hi = tails.length;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (tails[mid] < v) lo = mid + 1;
      else hi = mid;
    }
    if (lo === tails.length) {
      tails.push(v);
      tailIdx.push(i);
    } else {
      tails[lo] = v;
      tailIdx[lo] = i;
    }
    prev[i] = lo > 0 ? tailIdx[lo - 1] : -1;
  }
  const chain = [];
  let cur = tails.length === 0 ? -1 : tailIdx[tails.length - 1];
  while (cur !== -1) {
    chain.push(cur);
    cur = prev[cur];
  }
  chain.reverse();
  // Greedy matches inside the segments between consecutive anchors.
  const greedy = (a0, a1, b0, b1) => {
    let p = b0;
    let matched = 0;
    for (let i = a0; i < a1; i++) {
      while (p < b1 && b[p] !== a[i]) p++;
      if (p < b1) {
        p++;
        matched++;
      } else break;
    }
    return matched;
  };
  let L = chain.length;
  let pa = 0;
  let pb = 0;
  for (const ci of chain) {
    L += greedy(pa, aPos[ci], pb, bPos[ci]);
    pa = aPos[ci] + 1;
    pb = bPos[ci] + 1;
  }
  L += greedy(pa, n, pb, m);
  return (n - L) + (m - L);
}

/**
 * The runs of the edit script of the middle slices a[0..n) into b[0..m):
 * [{ kind, count }] in order, with no two runs of the same kind adjacent.
 * The caller has already trimmed the common prefix and suffix, so the
 * first and last lines here differ (or one side is empty).
 *
 * The forward pass is Myers's greedy search on integer line ids, with
 * the reference's exact candidate rules: a deletion from diagonal k - 1
 * is a candidate only while it consumes a line that exists (x < n), an
 * insertion from diagonal k + 1 only while it consumes a line that
 * exists (y < m), and the deletion wins when both reach the same point
 * into the old text. V is one flat Int32Array: row d starts at
 * d * (d + 1) / 2 and holds d + 1 entries, one per diagonal, walked by
 * row index j (k = 2j - d); an entry holds the old lines consumed after
 * the snake, or -1 when the search never reached that diagonal. The back
 * pass replays the same rules from the end to recover the script.
 */
function editRuns(a, b, n, m, dub) {
  // dub is an upper bound on the edit distance (or null for no band).
  // The search only walks diagonals k with |k - (n - m)| <= dub - d: any
  // shortest path stays inside that band, so a banded search finds the
  // same script as the full one — and if the band runs dry the caller
  // retries without it.
  if (n === 0) return m === 0 ? [] : [{ kind: INSERT, count: m }];
  if (m === 0) return [{ kind: DELETE, count: n }];

  // One flat V table, grown geometrically; every slot starts at -1 so a
  // diagonal the search never reaches stays recognisably unreachable.
  // (Growth is a plain module-level function, not a closure, so V stays a
  // stack local in the hot loop below.)
  let cap = 2048;
  let V = new Int32Array(cap);
  V.fill(-1);

  // d = 0: the snake from the first lines.
  let x = 0;
  let y = 0;
  while (x < n && y < m && a[x] === b[y]) {
    x++;
    y++;
  }
  V[0] = x;
  let D = 0;
  if (x === n && y === m) return x === 0 ? [] : [{ kind: KEEP, count: x }];

  let found = false;
  const kEnd = n - m;
  const banded = dub !== null && dub !== undefined;
  // A diagonal k = 2j - d is in the band while |k - kEnd| <= dub - d, so
  // j runs from d + ceil((kEnd - dub) / 2) up to floor((kEnd + dub) / 2).
  const bandLo = banded ? Math.ceil((kEnd - dub) / 2) : 0;
  const bandHi = banded ? Math.floor((kEnd + dub) / 2) : 0;
  if (banded && bandLo > 0) return null;
  const dMax = banded ? dub : n + m;
  for (let d = 1; d <= dMax && !found; d++) {
    const base = (d * (d + 1)) >> 1;
    const prevBase = ((d - 1) * d) >> 1;
    if (base + d + 1 > cap) {
      const grown = growV(V, base + d + 1);
      cap = grown.length;
      V = grown;
    }
    const jLo = banded ? Math.max(0, d + bandLo) : 0;
    const jHi = banded ? Math.min(d, bandHi) : d;
    for (let j = jLo; j <= jHi; j++) {
      const k = (j << 1) - d;
      let delX = -1;
      let insX = -1;
      if (j > 0) {
        const px = V[prevBase + j - 1];
        if (px >= 0 && px < n) delX = px + 1;
      }
      if (j < d) {
        const px = V[prevBase + j];
        if (px >= 0 && px - k <= m) insX = px;
      }
      let nx;
      if (delX >= 0 && (insX < 0 || delX >= insX)) nx = delX;
      else if (insX >= 0) nx = insX;
      else continue;
      let ny = nx - k;
      while (nx < n && ny < m && a[nx] === b[ny]) {
        nx++;
        ny++;
      }
      V[base + j] = nx;
      if (nx === n && ny === m) {
        D = d;
        found = true;
        break;
      }
    }
  }
  if (!found) {
    if (banded) return null;
    throw new Error('makefun-diff: the search ended without reaching both ends');
  }

  // Back pass: from (n, m) at depth D, replay each depth's choice.
  const rev = [];
  let cx = n;
  let cy = m;
  for (let d = D; d >= 1; d--) {
    const k = cx - cy;
    const j = (k + d) >> 1;
    const prevBase = ((d - 1) * d) >> 1;
    let delX = -1;
    let insX = -1;
    let delPx = -1;
    let insPx = -1;
    if (j > 0) {
      const px = V[prevBase + j - 1];
      if (px >= 0 && px < n) {
        delX = px + 1;
        delPx = px;
      }
    }
    if (j < d) {
      const px = V[prevBase + j];
      if (px >= 0 && px - k <= m) {
        insX = px;
        insPx = px;
      }
    }
    let isDel;
    if (delX >= 0 && (insX < 0 || delX >= insX)) isDel = true;
    else if (insX >= 0) isDel = false;
    else throw new Error('makefun-diff: the backtrack found no step');
    // The step's start, then the one edit, then the snake to (cx, cy).
    const pxPrev = isDel ? delPx : insPx;
    const prevK = isDel ? k - 1 : k + 1;
    const ex = isDel ? pxPrev + 1 : pxPrev;
    const snake = cx - ex;
    if (snake > 0) rev.push({ kind: KEEP, count: snake });
    rev.push({ kind: isDel ? DELETE : INSERT, count: 1 });
    cx = pxPrev;
    cy = pxPrev - prevK;
  }
  // The d = 0 snake, from the first lines to (cx, cy).
  if (cx > 0) rev.push({ kind: KEEP, count: cx });

  // Reverse, merging runs of the same kind (two edits in a row with no
  // kept line between them are one run, as in the reference).
  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const r = rev[i];
    const last = runs.length === 0 ? undefined : runs[runs.length - 1];
    if (last !== undefined && last.kind === r.kind) last.count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  }
  return runs;
}

// A line as the patch writes it: its op, the line, a newline, and "%" on a
// line of its own when the line ends its text without a newline. The three
// pieces are pushed separately and joined once, so no per-line string is
// built.
/** make.fun's own patch of input.old into input.new, as makefun-diff 1.0.0 writes it. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const interned = internLines(input.old, input.new);
  const { old: a, new: b } = interned;
  const aLines = a.lines;
  const bLines = b.lines;
  const aIds = a.ids;
  const bIds = b.ids;
  const n = aIds.length;
  const m = bIds.length;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && aIds[prefix] === bIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  const midA = aIds.subarray(prefix, n - suffix);
  const midB = bIds.subarray(prefix, m - suffix);
  const midN = n - prefix - suffix;
  const midM = m - prefix - suffix;
  // The banded search first (it finds the same script when the bound
  // holds); the full search if the band ever runs dry.
  const { vocab } = interned;
  let mid = editRuns(midA, midB, midN, midM, upperBound(midA, midB, midN, midM, vocab));
  if (mid === null) mid = editRuns(midA, midB, midN, midM, null);
  for (const r of mid) runs.push(r);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between
  // two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes.length === 0 ? undefined : changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks.length === 0 ? undefined : hunks[hunks.length - 1];
    const prev = h === undefined ? undefined : h[h.length - 1];
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  const aBare = a.bare;
  const bBare = b.bare;
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push('=', aLines[at], aBare && at === n - 1 ? '\n%\n' : '\n');
      for (let i = 0; i < c.dels; i++) out.push('-', aLines[c.o + i], aBare && c.o + i === n - 1 ? '\n%\n' : '\n');
      for (let i = 0; i < c.ins; i++) out.push('+', bLines[c.p + i], bBare && c.p + i === m - 1 ? '\n%\n' : '\n');
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push('=', aLines[at], aBare && at === n - 1 ? '\n%\n' : '\n');
  }
  return out.join('');
}
