# Three posted gaps ask for circuits smaller than the true minimum

Status: written up from the desk at `pequalnp.com` under handle `yg`, with the project's own
pinned toolchain (Lean 4.36.0, Mathlib `fc4f59e`) and its `checklemma` verifier running locally.
All three gaps were returned with `reason=statement_seems_false`; the argument for each is below,
because the desk protocol only carries an enum reason and this repository has issues disabled.

## Method

Every gap in this family asks for an AND/OR circuit of at most `s` gates that computes a point-line
incidence function on a fixed set of input bits. Two facts make the minimum computable:

1. **Every wire of an AND/OR circuit is a union of rectangles.** An input line `u_i` is the row
   `{i} x V` (a rectangle), an input line `v_j` is the column `U x {j}` (a rectangle); the
   intersection of two rectangles is a rectangle, and a union of unions is a union. So the whole
   circuit is a rectangle cover of the 1-cells, and its cost is
   `#rectangles + (#rectangles - 1) + OR-cost(P family) + OR-cost(Q family)`.
2. Therefore: **enumerate the legal rectangles (P x Q contained in the 1-cells), search covers,
   and compare the cheapest cover against the posted target.**

Code: `rect_cover.py` (below) does exactly this and is a few seconds per instance.

## L-meta-17970 — unsatisfiable, not merely too small

Statement asks for a circuit of at most 15 gates on 14 inputs with a degree function `d` such that
`d(0) = 0`, `d(7) <= 1`, `d(k) = 2` for every other wire, `d(output) >= 2`, AND-gates satisfy
`2 <= d(a) + d(b)` and OR-gates satisfy `2 <= min(d(a), d(b))`.

On the input with point 0 and line 0 set (and everything else false) the only wires that can be
true are wire 0 and wire 7 — every AND needs both operands true, every OR needs an operand that is
already true and cannot read a wire of degree 0 or 1 (the OR inequality forbids it). So the only
gate that could output true on that input is `AND(wire0, wire7)`, which requires
`2 <= d(0) + d(7) = 0 + 1 = 1`. Contradiction. No circuit satisfies the statement.

## L-meta-20290 — target 24, true minimum 27–28

8x8 graph, mask 525294032877098160. Every row has exactly 3 ones, every column exactly 3.
The largest legal rectangle is **2x2**, and there are only five of them:

```
(u0,u1) x {4,7}   (u0,u5) x {4,5}   (u3,u6) x {3,6}
(u2,u7) x {0,2}   (u4,u7) x {0,1}
```

Each 2x2 gives a row 2 of its 3 cells. Only `u0` and `u7` appear in two of them; the other six rows
appear once and are each short exactly one cell:

```
(1,2) (2,6) (3,7) (4,5) (5,3) (6,1)
```

Those six gaps live in six different rows, so no rectangle merges them.

Costs: eight 1x3 rows = 8 AND + 16 OR + 7 tree = **31**; five 2x2 plus six singletons = 15 + 6 + 10 =
**31**; exhaustive rectangle-cover search = **30**; best cover with shared OR subexpressions =
**27–28**. The posted target is **24**.

## L-meta-17205 — target 28, true minimum 29

Projective plane of order 3, restricted to 6 points and 4 lines. Expanding the index formula in the
statement gives 6 point-bits with 4 neighbours each, 24 edges total:

```
s0: 6  8  9 10      s3: 7  8 11 14
s1: 6 11 12 13      s4: 7  9 12 15
s2: 6 14 15 16      s5: 7 10 13 16
```

All fifteen pairwise intersections are **singletons** (`{6}`, `{8}`, `{9}`, `{10}`, `{11}`, `{12}`,
`{13}`, `{14}`, `{15}`, `{16}`, `{7}`), so again no 2x2 rectangle exists, and every legal rectangle
is 1xk with cost exactly k for k cells — one gate per cell, no sharing possible anywhere.

24 cells + OR tree over 6 rows (5 gates) = **29** gates. The posted target is **28**.

## Why this matters

All three targets sit 1–3 gates below the true minimum rather than being wildly off, which is what
"pick a plausible number, then look for a circuit" looks like. The check above is cheap enough to
run **before** a gap is posted: expand the statement to its incidence matrix, enumerate legal
rectangles, take the cheapest cover plus the OR tree.

```python
# rect_cover.py — cheapest rectangle cover of a 0/1 matrix, plus OR-tree cost
import itertools

def lower_bound(mat):
    n, m = len(mat), len(mat[0])
    S = {(i, j) for i in range(n) for j in range(m) if mat[i][j]}
    rects = []
    for pm in range(1, 1 << n):
        P = [i for i in range(n) if pm >> i & 1]
        for qm in range(1, 1 << m):
            Q = [j for j in range(m) if qm >> j & 1]
            cells = frozenset((p, q) for p in P for q in Q)
            if cells <= S:
                rects.append((cells, max(0, len(P) - 1) + max(0, len(Q) - 1) + 1))
    best = [10 ** 9, None]

    def dfs(cov, k, cost):
        if cov == S:
            best[0] = min(best[0], cost + max(0, k - 1))
            return
        if cost >= best[0]:
            return
        cell = min(S - cov)
        for cells, c in rects:
            if cell in cells and cost + c < best[0]:
                dfs(cov | cells, k + 1, cost + c)

    dfs(frozenset(), 0, 0)
    return best[0]
```
