#!/usr/bin/env python3
"""Exact rational, symbolic polynomial-ring, and orbit-certified graph-census
verifier (plus vector PDF figure generator) for Conjecture 1.1 (Laplacian
permanent frustration conjecture) and Theorems 1--6.

Uses Python 3 standard library only (zero external dependencies).

Default mode (no CLI arguments, read-only check for CI and sandboxed replay):
  python3 anc/verify_laplacian_frustration.py
  -> Recomputes all exact rational clique ratios (2 <= n <= 12), the orbit-sum
     certified non-isomorphic graph census (2 <= n <= 8, accounting for all
     270,566,474 labeled simple graphs and 254,438,028 no-isolate labeled graphs,
     together with exact connected simple-graph minima showing the n = 8 connected
     phase transition), symbolic integer polynomial identities for weighted n = 3,
     blade-weighted bowtie/windmill invariance, weighted n = 4 (Artin SOS), both
     the n = 4 octic and n = 5 decic support-restricted non-SOS dual functionals,
     transfer-matrix and K_4-star connected families (n = 4..16), and SRG(16,6,2,2)
     Rook vs. Shrikhande cospectral separation, asserting exact equality against
     anc/certificate_frustration.json and anc/MANIFEST.sha256.txt without
     modifying any file on disk.

Authoring regeneration mode:
  python3 anc/verify_laplacian_frustration.py --write
  -> Writes anc/certificate_frustration.json, draft/figures/fig1_frustration_spectrum.pdf,
     and anc/MANIFEST.sha256.txt.
"""

from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
import sys


POPCOUNT_256 = [bin(x).count("1") for x in range(256)]


# ---------------------------------------------------------------------------
# 1. Exact Gray-Code Integer Ryser Permanent & Frustration Ratio
# ---------------------------------------------------------------------------

def permanent_int(mat):
    """Exact permanent of an n x n integer matrix via Gray-code Ryser formula."""
    n = len(mat)
    if n == 0:
        return 1
    row_sums = [0] * n
    total = 0
    old_gray = 0
    sign = 1 if (n % 2 == 0) else -1
    for k in range(1, 1 << n):
        gray = k ^ (k >> 1)
        diff = gray ^ old_gray
        col = diff.bit_length() - 1
        if gray & diff:
            for r in range(n):
                row_sums[r] += mat[r][col]
        else:
            for r in range(n):
                row_sums[r] -= mat[r][col]
        sign = -sign
        prod = 1
        for s in row_sums:
            prod *= s
        total += sign * prod
        old_gray = gray
    return total


def graph_frustration_ratio(adj):
    """Return (per_L, per_Q, Fraction(per_L, per_Q)) for zero-diagonal integer adj."""
    n = len(adj)
    degs = [sum(row) for row in adj]
    if any(d <= 0 for d in degs):
        raise ValueError("isolated vertex encountered")
    lap = [[degs[i] if i == j else -adj[i][j] for j in range(n)] for i in range(n)]
    qlap = [[degs[i] if i == j else adj[i][j] for j in range(n)] for i in range(n)]
    pl = permanent_int(lap)
    pq = permanent_int(qlap)
    if pq <= 0:
        raise RuntimeError("nonpositive signless Laplacian permanent")
    return pl, pq, Fraction(pl, pq)


def frustration_floor(n):
    """Extremal clique-partition floor f(n) as an exact Fraction for n >= 2."""
    if n < 2:
        raise ValueError("n must be >= 2")
    if n == 2:
        return Fraction(1, 1)
    q, r = divmod(n, 3)
    if r == 0:
        return Fraction(3, 4) ** q
    if r == 1:
        return Fraction(5, 7) * (Fraction(3, 4) ** (q - 1))
    return Fraction(185, 276) * (Fraction(3, 4) ** (q - 1))


def is_bipartite(adj):
    """Exact 2-coloring check on an adjacency matrix."""
    n = len(adj)
    color = [-1] * n
    for start in range(n):
        if color[start] != -1:
            continue
        color[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v in range(n):
                if adj[u][v]:
                    if color[v] == -1:
                        color[v] = 1 - color[u]
                        stack.append(v)
                    elif color[v] == color[u]:
                        return False
    return True


def is_connected(adj):
    """Exact DFS connectivity check on an adjacency matrix."""
    n = len(adj)
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v, e in enumerate(adj[u]):
            if e and v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


# ---------------------------------------------------------------------------
# 2. Exact Single-Clique Table (2 <= n <= 12) & Truncated Exponential Identity
# ---------------------------------------------------------------------------

def verify_cliques_up_to_12():
    """Cross-check per(L(K_n)) and per(Q(K_n)) via Ryser and truncated exponentials."""
    records = []
    for n in range(2, 13):
        fact_n = math.factorial(n)
        sum_l = Fraction(0, 1)
        sum_q = Fraction(0, 1)
        for m in range(n + 1):
            fm = math.factorial(m)
            sum_l += Fraction((-n) ** m, fm)
            sum_q += Fraction((n - 2) ** m, fm)
        pl_closed = int(fact_n * ((-1) ** n) * sum_l)
        pq_closed = int(fact_n * sum_q)

        adj = [[0 if i == j else 1 for j in range(n)] for i in range(n)]
        pl_ryser, pq_ryser, ratio = graph_frustration_ratio(adj)
        if pl_closed != pl_ryser or pq_closed != pq_ryser:
            raise RuntimeError(f"K_{n} closed-form vs Ryser mismatch")
        fl = frustration_floor(n)
        if ratio < fl:
            raise RuntimeError(f"K_{n} violated frustration floor f({n})")
        if (n in (2, 3, 4, 5)) and ratio != fl:
            raise RuntimeError(f"K_{n} failed to attain f({n})")
        if (n >= 6) and not (ratio > fl):
            raise RuntimeError(f"K_{n} failed strict inequality Phi(K_n) > f(n)")
        records.append({
            "n": n,
            "per_L": pl_ryser,
            "per_Q": pq_ryser,
            "phi_num": ratio.numerator,
            "phi_den": ratio.denominator,
            "phi_float": round(float(ratio), 10),
            "floor_num": fl.numerator,
            "floor_den": fl.denominator,
            "floor_float": round(float(fl), 10),
        })
    return records


# ---------------------------------------------------------------------------
# 3. Orbit-Certified Complete Non-Isomorphic Graph Census (2 <= n <= 8)
# ---------------------------------------------------------------------------

def _edge_bit_table(n):
    pos = [[0] * n for _ in range(n)]
    idx = 0
    for i in range(n):
        for j in range(i + 1, n):
            pos[i][j] = pos[j][i] = 1 << idx
            idx += 1
    return pos


def canonicalize_graph(n, adj_rows, pos_table):
    """Return (canonical_bitmask, aut_size, canonical_adj) for an n-vertex graph.

    Partitions vertices by 2-round Weisfeiler-Leman degree/triangle invariants,
    enumerates only color-preserving permutations to maximize the upper-triangle
    adjacency bitmask, and counts exact |Aut(G)| as the number of permutations
    achieving that maximum bitmask.
    """
    degs = [POPCOUNT_256[r] for r in adj_rows]
    nbrs = [[j for j in range(n) if (adj_rows[i] >> j) & 1] for i in range(n)]
    tri = [sum(POPCOUNT_256[adj_rows[j] & adj_rows[i]] for j in nbrs[i]) for i in range(n)]
    c0 = [(degs[i], tri[i]) for i in range(n)]
    c1 = [(c0[i], tuple(sorted(c0[j] for j in nbrs[i]))) for i in range(n)]
    colors = [(c1[i], tuple(sorted(c1[j] for j in nbrs[i]))) for i in range(n)]

    groups = {}
    for v, c in enumerate(colors):
        groups.setdefault(c, []).append(v)
    ordered_keys = sorted(groups.keys(), reverse=True)
    ordered_groups = [groups[k] for k in ordered_keys]

    best_mask = -1
    aut_count = 0
    best_perm = None

    group_iters = [itertools.permutations(g) for g in ordered_groups]
    for tup_of_blocks in itertools.product(*group_iters):
        old_of_new = [v for blk in tup_of_blocks for v in blk]
        mask = 0
        for i_new in range(n):
            oi = old_of_new[i_new]
            row_oi = adj_rows[oi]
            p_row = pos_table[i_new]
            for j_new in range(i_new + 1, n):
                if (row_oi >> old_of_new[j_new]) & 1:
                    mask |= p_row[j_new]
        if mask > best_mask:
            best_mask = mask
            aut_count = 1
            best_perm = old_of_new
        elif mask == best_mask:
            aut_count += 1

    canon_adj = [
        [1 if ((adj_rows[best_perm[i]] >> best_perm[j]) & 1) else 0 for j in range(n)]
        for i in range(n)
    ]
    return best_mask, aut_count, canon_adj


def verify_census_up_to_8():
    """Inductively generate all non-isomorphic simple graphs for 1 <= n <= 8
    via minimum-degree vertex extension, certify completeness independently via
    sum_{[G]} n!/|Aut(G)| == 2^C(n, 2), verify Conjecture 1.1 on every no-isolate
    class, and determine the exact connected simple-graph minimum at each order.
    """
    expected_a000088 = {1: 1, 2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044, 8: 12346}
    expected_a001349 = {2: 1, 3: 2, 4: 6, 5: 21, 6: 112, 7: 853, 8: 11117}
    prev_classes = [[[0]]]  # n = 1: single 1x1 zero matrix
    summary_by_n = []

    for n in range(2, 9):
        pos_table = _edge_bit_table(n)
        seen = {}
        for g_prev in prev_classes:
            prev_degs = [sum(row) for row in g_prev]
            base_rows = [
                sum((1 << j) for j in range(n - 1) if g_prev[i][j])
                for i in range(n - 1)
            ]
            # Every n-vertex graph G has a vertex v of minimum degree; deleting v
            # yields an (n-1)-vertex graph G - v with deg_G(v) <= deg_G(u) for all u.
            for attach_mask in range(1 << (n - 1)):
                d_new = POPCOUNT_256[attach_mask]
                ok = True
                for i in range(n - 1):
                    if d_new > prev_degs[i] + ((attach_mask >> i) & 1):
                        ok = False
                        break
                if not ok:
                    continue
                rows = list(base_rows)
                for i in range(n - 1):
                    if (attach_mask >> i) & 1:
                        rows[i] |= (1 << (n - 1))
                rows.append(attach_mask)
                cmask, aut_sz, cadj = canonicalize_graph(n, rows, pos_table)
                if cmask not in seen:
                    seen[cmask] = (aut_sz, cadj)

        if len(seen) != expected_a000088[n]:
            raise RuntimeError(
                f"n={n}: found {len(seen)} classes, expected {expected_a000088[n]}"
            )

        fact_n = math.factorial(n)
        total_labeled = 0
        no_iso_classes = 0
        no_iso_labeled = 0
        connected_classes = 0
        bipartite_no_iso_classes = 0
        fl = frustration_floor(n)
        min_ratio = Fraction(2, 1)
        second_ratio = Fraction(2, 1)
        minimizer_count = 0
        minimizer_degs = None

        conn_min_ratio = Fraction(2, 1)
        conn_second_ratio = Fraction(2, 1)
        conn_min_count = 0
        conn_min_degs = None

        next_prev = []
        for cmask in sorted(seen.keys()):
            aut_sz, cadj = seen[cmask]
            next_prev.append(cadj)
            if fact_n % aut_sz != 0:
                raise RuntimeError(f"n={n}: |Aut|={aut_sz} does not divide {n}!")
            orbit_sz = fact_n // aut_sz
            total_labeled += orbit_sz

            degs = [sum(row) for row in cadj]
            if all(d > 0 for d in degs):
                no_iso_classes += 1
                no_iso_labeled += orbit_sz
                _, _, ratio = graph_frustration_ratio(cadj)
                bip = is_bipartite(cadj)
                if (ratio == 1) != bip:
                    raise RuntimeError(f"n={n}: bipartiteness dichotomy failed")
                if bip:
                    bipartite_no_iso_classes += 1
                if ratio > 1 or ratio <= 0:
                    raise RuntimeError(f"n={n}: ratio out of (0, 1]")
                if ratio < fl:
                    raise RuntimeError(
                        f"n={n}: counterexample found! ratio={ratio} < f({n})={fl}"
                    )
                if ratio < min_ratio:
                    second_ratio = min_ratio
                    min_ratio = ratio
                    minimizer_count = 1
                    minimizer_degs = tuple(sorted(degs))
                elif ratio == min_ratio:
                    minimizer_count += 1
                elif ratio < second_ratio:
                    second_ratio = ratio

                if is_connected(cadj):
                    connected_classes += 1
                    if ratio < conn_min_ratio:
                        conn_second_ratio = conn_min_ratio
                        conn_min_ratio = ratio
                        conn_min_count = 1
                        conn_min_degs = tuple(sorted(degs))
                    elif ratio == conn_min_ratio:
                        conn_min_count += 1
                    elif ratio < conn_second_ratio:
                        conn_second_ratio = ratio

        expected_labeled = 1 << (n * (n - 1) // 2)
        if total_labeled != expected_labeled:
            raise RuntimeError(
                f"n={n}: orbit sum {total_labeled} != 2^C({n},2) = {expected_labeled}"
            )
        if connected_classes != expected_a001349[n]:
            raise RuntimeError(
                f"n={n}: connected count {connected_classes} != {expected_a001349[n]}"
            )
        if min_ratio != fl:
            raise RuntimeError(f"n={n}: minimum ratio {min_ratio} != f({n}) = {fl}")
        if n >= 3 and minimizer_count != 1:
            raise RuntimeError(
                f"n={n}: expected unique unweighted minimizer class, got {minimizer_count}"
            )
        if n >= 3 and conn_min_count != 1:
            raise RuntimeError(
                f"n={n}: expected unique connected minimizer class, got {conn_min_count}"
            )

        summary_by_n.append({
            "n": n,
            "total_isomorphism_classes": len(seen),
            "total_labeled_graphs": total_labeled,
            "no_isolate_classes": no_iso_classes,
            "no_isolate_labeled_graphs": no_iso_labeled,
            "connected_classes": connected_classes,
            "bipartite_no_isolate_classes": bipartite_no_iso_classes,
            "min_phi_num": min_ratio.numerator,
            "min_phi_den": min_ratio.denominator,
            "second_phi_num": None if second_ratio == 2 else second_ratio.numerator,
            "second_phi_den": None if second_ratio == 2 else second_ratio.denominator,
            "unique_minimizer_degrees": list(minimizer_degs),
            "connected_min_phi_num": conn_min_ratio.numerator,
            "connected_min_phi_den": conn_min_ratio.denominator,
            "connected_second_phi_num": None if conn_second_ratio == 2 else conn_second_ratio.numerator,
            "connected_second_phi_den": None if conn_second_ratio == 2 else conn_second_ratio.denominator,
            "connected_minimizer_degrees": list(conn_min_degs),
        })
        prev_classes = next_prev

    # Assert exact connected phase transition at n = 8:
    # For 2 <= n <= 7, connected minimizer is K_n (degrees [n-1]*n);
    # at n = 8, connected minimizer is K_4---K_4 (3109/5485, degrees [3,3,3,3,3,3,4,4])
    # and runner-up is K_3---K_5 (16199/28293).
    for row in summary_by_n:
        nv = row["n"]
        if nv <= 7:
            if row["connected_minimizer_degrees"] != [nv - 1] * nv:
                raise RuntimeError(f"n={nv}: expected K_{nv} as connected minimizer")
        elif nv == 8:
            if (row["connected_min_phi_num"], row["connected_min_phi_den"]) != (3109, 5485):
                raise RuntimeError("n=8: expected connected minimum 3109/5485 (K_4---K_4)")
            if (row["connected_second_phi_num"], row["connected_second_phi_den"]) != (16199, 28293):
                raise RuntimeError("n=8: expected connected runner-up 16199/28293 (K_3---K_5)")

    return summary_by_n


# ---------------------------------------------------------------------------
# 4. Symbolic Multivariate Polynomial Ring over Z (Theorems 2, 3, & 4)
# ---------------------------------------------------------------------------

class ZPoly:
    """Exact sparse multivariate polynomial over Z in a fixed arity."""

    def __init__(self, arity, terms=None):
        self.arity = arity
        self.terms = {}
        if terms:
            for exp, coeff in terms.items():
                if coeff != 0:
                    self.terms[exp] = int(coeff)

    @classmethod
    def const(cls, arity, val):
        return cls(arity, {(0,) * arity: int(val)})

    @classmethod
    def var(cls, arity, idx):
        e = [0] * arity
        e[idx] = 1
        return cls(arity, {tuple(e): 1})

    def __add__(self, other):
        if isinstance(other, int):
            other = ZPoly.const(self.arity, other)
        out = dict(self.terms)
        for e, c in other.terms.items():
            nc = out.get(e, 0) + c
            if nc == 0:
                out.pop(e, None)
            else:
                out[e] = nc
        return ZPoly(self.arity, out)

    def __radd__(self, other):
        return self.__add__(other)

    def __neg__(self):
        return ZPoly(self.arity, {e: -c for e, c in self.terms.items()})

    def __sub__(self, other):
        if isinstance(other, int):
            other = ZPoly.const(self.arity, other)
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, int):
            if other == 0:
                return ZPoly(self.arity)
            return ZPoly(self.arity, {e: c * other for e, c in self.terms.items()})
        out = {}
        for e1, c1 in self.terms.items():
            for e2, c2 in other.terms.items():
                e = tuple(x + y for x, y in zip(e1, e2))
                nc = out.get(e, 0) + c1 * c2
                if nc == 0:
                    out.pop(e, None)
                else:
                    out[e] = nc
        return ZPoly(self.arity, out)

    def __rmul__(self, other):
        return self.__mul__(other)

    def __pow__(self, k):
        res = ZPoly.const(self.arity, 1)
        for _ in range(k):
            res = res * self
        return res

    def __eq__(self, other):
        if isinstance(other, int):
            other = ZPoly.const(self.arity, other)
        return self.terms == other.terms


def permanent_poly(mat):
    """Exact permanent of a small matrix of ZPoly entries by S_n summation."""
    n = len(mat)
    arity = mat[0][0].arity
    acc = ZPoly.const(arity, 0)
    for perm in itertools.permutations(range(n)):
        prod = ZPoly.const(arity, 1)
        for i in range(n):
            prod = prod * mat[i][perm[i]]
        acc = acc + prod
    return acc


def verify_n5_hilbert_dual():
    """Verify 10-variable P_5 = (276*per(L_5) - 185*per(Q_5))/2, 3-round diagonal
    support elimination, PSD nonnegativity of the {4, 6, 9} functional Lambda_5
    on all surviving F_2^10 parity blocks, and Lambda_5(P_5) == -2180 < 0.
    """
    edges5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    e2i = {}
    for idx, (u, v) in enumerate(edges5):
        e2i[(u, v)] = e2i[(v, u)] = idx

    SHIFTS = [3 * i for i in range(10)]
    VAR_BIT = [1 << (3 * i) for i in range(10)]

    def pmul(a, b):
        out = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                k = k1 + k2
                nv = out.get(k, 0) + v1 * v2
                if nv:
                    out[k] = nv
                else:
                    out.pop(k, None)
        return out

    degs5 = []
    for u in range(5):
        d = {}
        for v in range(5):
            if u != v:
                d[VAR_BIT[e2i[(u, v)]]] = 1
        degs5.append(d)

    per_l, per_q = {}, {}
    for perm in itertools.permutations(range(5)):
        pl, pq = {0: 1}, {0: 1}
        for i in range(5):
            j = perm[i]
            if i == j:
                pl = pmul(pl, degs5[i])
                pq = pmul(pq, degs5[i])
            else:
                b = VAR_BIT[e2i[(i, j)]]
                pl = pmul(pl, {b: -1})
                pq = pmul(pq, {b: 1})
        for k, v in pl.items():
            per_l[k] = per_l.get(k, 0) + v
            if per_l[k] == 0:
                del per_l[k]
        for k, v in pq.items():
            per_q[k] = per_q.get(k, 0) + v
            if per_q[k] == 0:
                del per_q[k]

    p5 = {}
    for k in set(per_l) | set(per_q):
        val = 276 * per_l.get(k, 0) - 185 * per_q.get(k, 0)
        if val % 2 != 0:
            raise RuntimeError("276*per(L_5) - 185*per(Q_5) not divisible by 2")
        if val != 0:
            p5[k] = val // 2

    if len(p5) != 792 or sum(p5.values()) != 0:
        raise RuntimeError(f"unexpected P_5 support size {len(p5)} or sum {sum(p5.values())}")

    def unpack10(code):
        return tuple((code >> s) & 7 for s in SHIFTS)

    def pack10(tup):
        c = 0
        for s, v in zip(SHIFTS, tup):
            if v:
                c |= (v << s)
        return c

    # Generate all 1,452 degree-5 u-monomials with exponents in {0, 1, 2}
    u_mons = []
    def gen_u(idx, rem, cur):
        if idx == 10:
            if rem == 0:
                u_mons.append(pack10(cur))
            return
        for e in range(min(2, rem) + 1):
            cur.append(e)
            gen_u(idx + 1, rem - e, cur)
            cur.pop()
    gen_u(0, 5, [])
    if len(u_mons) != 1452:
        raise RuntimeError("expected 1452 degree-5 u-monomials")

    par_mask = sum(1 << s for s in SHIFTS)
    pblocks = {}
    for c in u_mons:
        pblocks.setdefault(c & par_mask, []).append(c)

    # 3-round diagonal zero-elimination
    surv = set(u_mons)
    elim_counts = []
    while True:
        off_diag = set()
        for bl in pblocks.values():
            bls = [x for x in bl if x in surv]
            L = len(bls)
            for i in range(L):
                ci = bls[i]
                for j in range(i + 1, L):
                    off_diag.add((ci + bls[j]) >> 1)
        rem = {c for c in surv if (c not in p5) and (c not in off_diag)}
        if not rem:
            break
        elim_counts.append(len(rem))
        surv -= rem

    if elim_counts != [300, 330, 30] or len(surv) != 792:
        raise RuntimeError(f"unexpected H_5 elimination counts {elim_counts}, remaining {len(surv)}")

    # Define {4, 6, 9} S_5-invariant functional Lambda_5 by generating the three >4 orbits:
    #   weight 9: 4-star with one ray doubled: e_(0,1)^2 e_(0,2) e_(0,3) e_(0,4)
    #   weight 6: 3-star with doubled ray + far pendant: e_(0,1)^2 e_(0,2) e_(0,3) e_(1,4)
    #   weight 6: 4-star + one chord: e_(0,1) e_(0,2) e_(0,3) e_(0,4) e_(1,2)
    #   weight 4: all other degree-5 exp<=2 monomials
    special_reps = [
        ([(0, 1, 2), (0, 2, 1), (0, 3, 1), (0, 4, 1)], 9),
        ([(0, 1, 2), (0, 2, 1), (0, 3, 1), (1, 4, 1)], 6),
        ([(0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 4, 1), (1, 2, 1)], 6),
    ]
    weight_map = {}
    for spec, w_val in special_reps:
        for perm in itertools.permutations(range(5)):
            tup = [0] * 10
            for u, v, mult in spec:
                tup[e2i[(perm[u], perm[v])]] = mult
            weight_map[pack10(tup)] = w_val

    def lam5(code):
        return weight_map.get(code, 4)

    # Verify exact PSD structure on EVERY ONE of the surviving parity blocks across F_2^10
    surv_blocks_checked = 0
    for bl in pblocks.values():
        bls = [x for x in bl if x in surv]
        if not bls:
            continue
        surv_blocks_checked += 1
        d = len(bls)
        mat = [[lam5((bls[i] + bls[j]) >> 1) for j in range(d)] for i in range(d)]
        # Verify exact Cholesky / PSD by checking every matrix matches one of the 4 exact SOS forms:
        #   dim 1: [4] or [6]
        #   dim 4: all-4s (4 J_4) OR rank-1 outer product of perm of (3, 2, 2, 2)
        #   dim 6: all-4s (4 J_6) OR 4 J_6 + 2 (e_p + e_q)(e_p + e_q)^T for two indices p, q with diag 6
        if d == 1:
            if mat[0][0] not in (4, 6):
                raise RuntimeError(f"unexpected 1D block entry {mat[0][0]}")
        elif d == 4:
            diags = sorted(mat[i][i] for i in range(4))
            if diags == [4, 4, 4, 4]:
                if any(mat[i][j] != 4 for i in range(4) for j in range(4)):
                    raise RuntimeError("dim-4 block with diag 4 is not 4*J_4")
            elif diags == [4, 4, 4, 9]:
                vec = [3 if mat[i][i] == 9 else 2 for i in range(4)]
                if any(mat[i][j] != vec[i] * vec[j] for i in range(4) for j in range(4)):
                    raise RuntimeError("dim-4 star block failed rank-1 (3,2,2,2) factorization")
            else:
                raise RuntimeError(f"unexpected dim-4 diagonal {diags}")
        elif d == 6:
            diags = sorted(mat[i][i] for i in range(6))
            if diags == [4, 4, 4, 4, 4, 4]:
                if any(mat[i][j] != 4 for i in range(6) for j in range(6)):
                    raise RuntimeError("dim-6 block with diag 4 is not 4*J_6")
            elif diags == [4, 4, 4, 4, 6, 6]:
                six_idx = [1 if mat[i][i] == 6 else 0 for i in range(6)]
                if any(mat[i][j] != 4 + 2 * six_idx[i] * six_idx[j] for i in range(6) for j in range(6)):
                    raise RuntimeError("dim-6 block failed 4*J_6 + 2*v*v^T factorization")
            else:
                raise RuntimeError(f"unexpected dim-6 diagonal {diags}")
        else:
            raise RuntimeError(f"unexpected surviving block dimension {d}")

    dual_val_p5 = sum(coeff * lam5(code) for code, coeff in p5.items())
    if dual_val_p5 != -2180:
        raise RuntimeError(f"Lambda_5(P_5) = {dual_val_p5}, expected -2180")

    return {
        "p5_monomial_count": len(p5),
        "elimination_rounds": elim_counts,
        "surviving_u_monomials": len(surv),
        "surviving_parity_blocks_checked": surv_blocks_checked,
        "hilbert_dual_value_on_p5": dual_val_p5,
    }


def verify_symbolic_identities():
    """Verify exact Z-polynomial identities for n = 3, blade-weighted bowtie,
    n = 4 Artin SOS & Hilbert dual, and n = 5 Hilbert dual.
    """
    # (a) Weighted n = 3 SOS identity
    a3, b3, c3 = [ZPoly.var(3, i) for i in range(3)]
    lap3 = [[a3 + b3, -a3, -b3], [-a3, a3 + c3, -c3], [-b3, -c3, b3 + c3]]
    qlap3 = [[a3 + b3, a3, b3], [a3, a3 + c3, c3], [b3, c3, b3 + c3]]
    lhs3 = 4 * permanent_poly(lap3) - 3 * permanent_poly(qlap3)
    rhs3 = 2 * (c3 * (a3 - b3) ** 2 + b3 * (a3 - c3) ** 2 + a3 * (b3 - c3) ** 2)
    if lhs3 != rhs3:
        raise RuntimeError("n = 3 symbolic SOS identity failed")

    # (a2) Blade-weighted 5-vertex bowtie Wd(3, 2; c_1, c_2) exact permanent invariance
    c1, c2 = ZPoly.var(2, 0), ZPoly.var(2, 1)
    z0 = ZPoly.const(2, 0)
    lap_bow = [
        [2 * c1, -c1, -c1, z0, z0],
        [-c1, 2 * c1, -c1, z0, z0],
        [-c1, -c1, 2 * c1 + 2 * c2, -c2, -c2],
        [z0, z0, -c2, 2 * c2, -c2],
        [z0, z0, -c2, -c2, 2 * c2],
    ]
    qlap_bow = [
        [2 * c1, c1, c1, z0, z0],
        [c1, 2 * c1, c1, z0, z0],
        [c1, c1, 2 * c1 + 2 * c2, c2, c2],
        [z0, z0, c2, 2 * c2, c2],
        [z0, z0, c2, c2, 2 * c2],
    ]
    pl_bow = permanent_poly(lap_bow)
    pq_bow = permanent_poly(qlap_bow)
    if pl_bow != 60 * (c1 ** 2) * (c2 ** 2) * (c1 + c2):
        raise RuntimeError("weighted bowtie Laplacian permanent identity failed")
    if pq_bow != 80 * (c1 ** 2) * (c2 ** 2) * (c1 + c2):
        raise RuntimeError("weighted bowtie signless Laplacian permanent identity failed")

    # (b) Weighted n = 4 gap polynomial P_4 in Z[a, b, c, x, y, z]
    a, b, c, x, y, z = [ZPoly.var(6, i) for i in range(6)]
    d1, d2, d3, d4 = a + b + c, a + y + z, b + x + z, c + x + y
    lap4 = [
        [d1, -a, -b, -c],
        [-a, d2, -z, -y],
        [-b, -z, d3, -x],
        [-c, -y, -x, d4],
    ]
    qlap4 = [
        [d1, a, b, c],
        [a, d2, z, y],
        [b, z, d3, x],
        [c, y, x, d4],
    ]
    p4 = (
        d1 * d2 * d3 * d4
        + (a ** 2 * d3 * d4 + x ** 2 * d1 * d2 + b ** 2 * d2 * d4
           + y ** 2 * d1 * d3 + c ** 2 * d2 * d3 + z ** 2 * d1 * d4)
        + (a * x + b * y + c * z) ** 2
        - 12 * (a * b * z * d4 + a * c * y * d3 + b * c * x * d2 + x * y * z * d1)
    )
    if 7 * permanent_poly(lap4) - 5 * permanent_poly(qlap4) != 2 * p4:
        raise RuntimeError("n = 4 symbolic gap identity 7*per(L) - 5*per(Q) == 2*P_4 failed")

    edges = [(1, 2), (1, 3), (1, 4), (3, 4), (2, 4), (2, 3)]
    reps = [
        ((2, 2, 0, 0, 0, 0), 0),   # a^2 b^2 (coeff 0)
        ((2, 0, 0, 2, 0, 0), 4),   # a^2 x^2 (l1 = 4)
        ((1, 1, 0, 0, 0, 2), 0),   # a b z^2 (coeff 0)
        ((1, 1, 2, 0, 0, 0), 9),   # a b c^2 (l3 = 9)
        ((2, 1, 0, 0, 1, 0), 8),   # a^2 b y (l4 = 8)
        ((1, 2, 0, 0, 1, 0), 4),   # a b^2 y (l5 = 4)
        ((1, 1, 0, 1, 1, 0), 4),   # a b x y (l6 = 4)
        ((1, 1, 1, 0, 0, 1), 6),   # a b c z (l7 = 6)
    ]
    edge_idx = {}
    for k, (u, v) in enumerate(edges):
        edge_idx[(u, v)] = k
        edge_idx[(v, u)] = k
    exp_weight = {}
    for base_exp, w in reps:
        for perm in itertools.permutations((1, 2, 3, 4)):
            mapped = [0] * 6
            for k, (u, v) in enumerate(edges):
                mapped[edge_idx[(perm[u - 1], perm[v - 1])]] = base_exp[k]
            exp_weight[tuple(mapped)] = w

    dual_sum = 0
    for exp, coeff in p4.terms.items():
        if any(ei > 2 for ei in exp):
            raise RuntimeError(f"unexpected exponent > 2 in P_4: {exp}")
        if exp not in exp_weight:
            raise RuntimeError(f"unclassified monomial in P_4: {exp}")
        if exp in ((2, 2, 0, 0, 0, 0), (1, 1, 0, 0, 0, 2)):
            raise RuntimeError("adjacent-squared or triangle-doubled monomial nonzero in P_4")
        dual_sum += coeff * exp_weight[exp]
    if dual_sum != -24:
        raise RuntimeError(f"Hilbert dual value on P_4 was {dual_sum}, expected -24")

    # (c) Shift identity in Z[x, da, db, dc, dy, dz]
    xs, da, db, dc, dy, dz = [ZPoly.var(6, i) for i in range(6)]
    a_s, b_s, c_s, y_s, z_s = xs + da, xs + db, xs + dc, xs + dy, xs + dz
    d1s = a_s + b_s + c_s
    d2s = a_s + y_s + z_s
    d3s = b_s + xs + z_s
    d4s = c_s + xs + y_s
    p4_shifted = (
        d1s * d2s * d3s * d4s
        + (a_s ** 2 * d3s * d4s + xs ** 2 * d1s * d2s + b_s ** 2 * d2s * d4s
           + y_s ** 2 * d1s * d3s + c_s ** 2 * d2s * d3s + z_s ** 2 * d1s * d4s)
        + (a_s * xs + b_s * y_s + c_s * z_s) ** 2
        - 12 * (a_s * b_s * z_s * d4s + a_s * c_s * y_s * d3s
                + b_s * c_s * xs * d2s + xs * y_s * z_s * d1s)
    )

    q2 = (
        4 * da ** 2 + 4 * (db - dy) ** 2 + 4 * (dc - dz) ** 2
        + 8 * (da - db - dy) ** 2 + 8 * (da - dc - dz) ** 2
        + 8 * (db + dy - dc - dz) ** 2
    )

    b2 = 6 * (db + dc + dy + dz)
    b1_tilde = 18 * (db * dz + dc * dy) + 18 * (db * dc + dy * dz) + 4 * (db * dy + dc * dz)
    b0 = (
        4 * (dy * dz ** 2) + 6 * (dy ** 2 * dz) + 12 * (dc * dz ** 2) + 2 * (dc * dy ** 2)
        + 16 * (dc ** 2 * dz) + 6 * (dc ** 2 * dy) + 6 * (db * dz ** 2) + 16 * (db * dy ** 2)
        + 6 * (db * dc ** 2) + 6 * (db ** 2 * dz) + 14 * (db ** 2 * dy) + 2 * (db ** 2 * dc)
        + 2 * (dy * (db - dz) ** 2) + 2 * (dc * (db - dy) ** 2)
        + 2 * (dc * (db - dz) ** 2) + 2 * (dc * (dy - dz) ** 2)
    )
    q3 = b2 * da ** 2 + (6 * (db - dz) ** 2 + 6 * (dc - dy) ** 2 - b1_tilde) * da + b0

    a2 = 2 * (db + dz) * (dc + dy)
    a1_tilde = 6 * (dc + dy) * db * dz + 6 * (db + dz) * dc * dy
    a0 = (
        (db + dc) * (dy + dz) * (db + dz) * (dc + dy)
        + db ** 2 * (dy + dz) * (dc + dy) + dz ** 2 * (db + dc) * (dc + dy)
        + dy ** 2 * (db + dc) * (db + dz) + dc ** 2 * (dy + dz) * (db + dz)
        + (db * dy + dc * dz) ** 2
    )
    q4 = (
        a2 * da ** 2
        + (2 * (dc + dy) * (db - dz) ** 2 + 2 * (db + dz) * (dc - dy) ** 2 - a1_tilde) * da
        + a0
    )

    if p4_shifted != q2 * xs ** 2 + q3 * xs + q4:
        raise RuntimeError("minimum-edge shift decomposition P_4 == Q_2*x^2 + Q_3*x + Q_4 failed")

    diff3_sos = (
        384 * (dc * dz ** 3) + 24 * (dc * dy * dz ** 2) + 24 * (dc * dy ** 3)
        + 568 * (dc ** 2 * dz ** 2) + 384 * (dc ** 3 * dz) + 24 * (db * dz ** 3)
        + 24 * (db * dy ** 2 * dz) + 384 * (db * dy ** 3) + 24 * (db * dc ** 3)
        + 568 * (db ** 2 * dy ** 2) + 384 * (db ** 3 * dy) + 24 * (db ** 3 * dc)
        + 162 * (dy * dz * (db - dc) ** 2) + 126 * (dy * dz * (db - dz) ** 2)
        + 126 * (dy * dz * (dc - dy) ** 2) + 18 * (dy * dz * (dy - dz) ** 2)
        + 126 * (dc * dy * (db - dc) ** 2) + 162 * (dc * dy * (db - dz) ** 2)
        + 18 * (dc * dy * (dc - dy) ** 2) + 102 * (dc * dy * (dy - dz) ** 2)
        + 126 * (db * dz * (db - dc) ** 2) + 18 * (db * dz * (db - dz) ** 2)
        + 162 * (db * dz * (dc - dy) ** 2) + 102 * (db * dz * (dy - dz) ** 2)
        + 18 * (db * dc * (db - dc) ** 2) + 102 * (db * dc * (db - dz) ** 2)
        + 102 * (db * dc * (dc - dy) ** 2) + 186 * (db * dc * (dy - dz) ** 2)
        + 184 * (db * dy - dc * dz) ** 2
    )
    if 4 * b2 * b0 - b1_tilde ** 2 != diff3_sos:
        raise RuntimeError("Artin discriminant SOS identity 4*B_2*B_0 - B_1_tilde^2 failed")

    diff4_sos = (
        16 * (dc * dy ** 2 * dz ** 3) + 10 * (dc * dy ** 3 * dz ** 2) + 48 * (dc ** 2 * dy * dz ** 3)
        + 32 * (dc ** 3 * dz ** 3) + 14 * (dc ** 3 * dy * dz ** 2) + 10 * (db * dy ** 2 * dz ** 3)
        + 16 * (db * dy ** 3 * dz ** 2) + 28 * (db * dc * dy * dz ** 3) + 28 * (db * dc * dy ** 3 * dz)
        + 14 * (db * dc ** 2 * dz ** 3) + 24 * (db * dc ** 2 * dy * dz ** 2) + 48 * (db * dc ** 3 * dz ** 2)
        + 28 * (db * dc ** 3 * dy * dz) + 48 * (db ** 2 * dy ** 3 * dz) + 24 * (db ** 2 * dc * dy ** 2 * dz)
        + 14 * (db ** 2 * dc * dy ** 3) + 16 * (db ** 2 * dc ** 3 * dz) + 10 * (db ** 2 * dc ** 3 * dy)
        + 14 * (db ** 3 * dy ** 2 * dz) + 32 * (db ** 3 * dy ** 3) + 28 * (db ** 3 * dc * dy * dz)
        + 48 * (db ** 3 * dc * dy ** 2) + 10 * (db ** 3 * dc ** 2 * dz) + 16 * (db ** 3 * dc ** 2 * dy)
        + 2 * (dc * dy * dz ** 2 * (dc - dy) ** 2) + 2 * (db * dy ** 2 * dz * (db - dz) ** 2)
        + 4 * (db * dc * dy * dz * (db - dc) ** 2) + 4 * (db * dc * dy * dz * (dy - dz) ** 2)
        + 2 * (db * dc ** 2 * dz * (db - dz) ** 2) + 2 * (db ** 2 * dc * dy * (dc - dy) ** 2)
        + 4 * (dc * dy * (db * dc - dy * dz) ** 2) + 4 * (db * dz * (db * dc - dy * dz) ** 2)
    )
    if 4 * a2 * a0 - a1_tilde ** 2 != diff4_sos:
        raise RuntimeError("Artin discriminant SOS identity 4*A_2*A_0 - A_1_tilde^2 failed")

    # (d) Order n = 5 Hilbert non-SOS separating functional Lambda_5(P_5) = -2180
    n5_dual_info = verify_n5_hilbert_dual()

    return {
        "n3_sos_terms": len(rhs3.terms),
        "bowtie_weighted_identity": "4*per(L) == 3*per(Q) == 240*c1^2*c2^2*(c1+c2)",
        "p4_monomial_count": len(p4.terms),
        "hilbert_dual_value_on_p4": dual_sum,
        "q2_squares": 6,
        "b0_squares": 4,
        "diff3_squares": 17,
        "diff4_squares": 8,
        "n5_hilbert_dual": n5_dual_info,
    }


# ---------------------------------------------------------------------------
# 5. Windmills, Connected Families (Transfer Matrix & K_4-Stars), & SRG(16,6,2,2)
# ---------------------------------------------------------------------------

def _mat_mul2(a, b):
    return [
        [a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]],
        [a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]],
    ]


def _mat_pow2(a, p):
    res = [[1, 0], [0, 1]]
    for _ in range(p):
        res = _mat_mul2(res, a)
    return res


def verify_special_witnesses():
    """Verify directed C_3 collapse, odd cycles, windmill invariance (m = 1..4),
    transfer-matrix triangle chains (k = 2..5), K_4-hub stars (q = 1..4),
    barbell crossings (n = 8..12), and SRG(16,6,2,2) cospectral separation.
    """
    # (a) Irreversible directed 3-cycle C_3: I_3 - C_3 vs I_3 + C_3
    i_minus_c3 = [[1, -1, 0], [0, 1, -1], [-1, 0, 1]]
    i_plus_c3 = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
    p_minus_c3 = permanent_int(i_minus_c3)
    p_plus_c3 = permanent_int(i_plus_c3)
    if p_minus_c3 != 0 or p_plus_c3 != 2:
        raise RuntimeError("directed 3-cycle permanent collapse check failed")

    # (b) Odd cycles C_3, C_5, C_7 (companion Pell formula)
    odd_cycles = {}
    for k, expected in ((3, Fraction(3, 4)), (5, Fraction(20, 21)), (7, Fraction(119, 120))):
        adj = [[0] * k for _ in range(k)]
        for i in range(k):
            adj[i][(i + 1) % k] = adj[(i + 1) % k][i] = 1
        _, _, r = graph_frustration_ratio(adj)
        if r != expected:
            raise RuntimeError(f"C_{k} ratio {r} != {expected}")
        odd_cycles[f"C_{k}"] = f"{r.numerator}/{r.denominator}"

    # (c) Friendship / windmill cacti Wd(3, m) for m = 1..4: exact 3/4 invariance
    windmills = []
    for m in range(1, 5):
        nw = 2 * m + 1
        adj = [[0] * nw for _ in range(nw)]
        for j in range(m):
            u, v = 2 * j + 1, 2 * j + 2
            for x, y in ((0, u), (0, v), (u, v)):
                adj[x][y] = adj[y][x] = 1
        pl_w, pq_w, r_w = graph_frustration_ratio(adj)
        if pl_w != 12 * (5 ** (m - 1)) * m or pq_w != 16 * (5 ** (m - 1)) * m or r_w != Fraction(3, 4):
            raise RuntimeError(f"windmill Wd(3,{m}) invariance check failed")
        windmills.append({"m": m, "n": nw, "per_L": pl_w, "per_Q": pq_w, "phi": "3/4"})

    # (d) Connected bridged k-triangle chains G_{3k}^{chain} (k = 2..5) vs 2x2 transfer matrix
    m_minus = [[24, 7], [7, 2]]
    m_plus = [[28, 7], [7, 2]]
    triangle_chains = []
    for k in range(2, 6):
        nc = 3 * k
        adj = [[0] * nc for _ in range(nc)]
        for blk in range(k):
            u, v, w = 3 * blk, 3 * blk + 1, 3 * blk + 2
            for x, y in ((u, v), (v, w), (u, w)):
                adj[x][y] = adj[y][x] = 1
        for blk in range(k - 1):
            u, v = 3 * blk + 2, 3 * (blk + 1)
            adj[u][v] = adj[v][u] = 1
        pl_c, pq_c, r_c = graph_frustration_ratio(adj)
        pm = _mat_pow2(m_minus, k - 2)
        pp = _mat_pow2(m_plus, k - 2)
        pl_tm = 17 * (17 * pm[0][0] + 5 * pm[1][0]) + 5 * (17 * pm[0][1] + 5 * pm[1][1])
        pq_tm = 21 * (21 * pp[0][0] + 5 * pp[1][0]) + 5 * (21 * pp[0][1] + 5 * pp[1][1])
        if (pl_c, pq_c) != (pl_tm, pq_tm):
            raise RuntimeError(f"triangle chain transfer-matrix mismatch at k={k}")
        triangle_chains.append({
            "k": k,
            "n": nc,
            "per_L": pl_c,
            "per_Q": pq_c,
            "phi_num": r_c.numerator,
            "phi_den": r_c.denominator,
            "phi_float": round(float(r_c), 10),
        })

    if Fraction(triangle_chains[2]["phi_num"], triangle_chains[2]["phi_den"]) != Fraction(106445, 206389):
        raise RuntimeError("G_12^chain ratio != 106445/206389")

    # (e) Connected K_4-hub stars T_q^{(4)} (q = 1..4, n = 4, 8, 12, 16) vs closed form
    k4_stars = []
    for q in range(1, 5):
        ns = 4 * q
        adj = [[0] * ns for _ in range(ns)]
        for blk in range(q):
            base = 4 * blk
            for i in range(4):
                for j in range(i + 1, 4):
                    adj[base + i][base + j] = adj[base + j][base + i] = 1
            if blk >= 1:
                adj[0][base] = adj[base][0] = 1
        pl_s, pq_s, r_s = graph_frustration_ratio(adj)
        if q == 1:
            pl_cf, pq_cf = 120, 168
        else:
            pl_cf = (34 * q + 86) * (154 ** (q - 1)) + (q - 1) * 1156 * (154 ** (q - 2))
            pq_cf = (38 * q + 130) * (206 ** (q - 1)) + (q - 1) * 1444 * (206 ** (q - 2))
        if (pl_s, pq_s) != (pl_cf, pq_cf):
            raise RuntimeError(f"T_{q}^(4) closed-form mismatch")
        k4_stars.append({
            "q": q,
            "n": ns,
            "per_L": pl_s,
            "per_Q": pq_s,
            "phi_num": r_s.numerator,
            "phi_den": r_s.denominator,
            "phi_float": round(float(r_s), 10),
        })

    # Verify ordering at n = 12: f(12) < Phi(T_3^{(4)}) < Phi(G_{12}^{chain}) < Phi(K_{12})
    k12 = [[0 if i == j else 1 for j in range(12)] for i in range(12)]
    _, _, ratio_k12 = graph_frustration_ratio(k12)
    fl12 = frustration_floor(12)
    ratio_t3 = Fraction(k4_stars[2]["phi_num"], k4_stars[2]["phi_den"])
    ratio_ch12 = Fraction(triangle_chains[2]["phi_num"], triangle_chains[2]["phi_den"])
    if not (fl12 < ratio_t3 < ratio_ch12 < ratio_k12):
        raise RuntimeError("n=12 connected ordering f(12) < Phi(T_3^(4)) < Phi(G_12^chain) < Phi(K_12) failed")

    # (f) Cospectral SRG(16, 6, 2, 2): 4x4 Rook graph vs Shrikhande graph
    rook = [[0] * 16 for _ in range(16)]
    shrik = [[0] * 16 for _ in range(16)]
    shrik_shifts = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
    for r1 in range(4):
        for c1 in range(4):
            u = 4 * r1 + c1
            for r2 in range(4):
                for c2 in range(4):
                    v = 4 * r2 + c2
                    if u != v and (r1 == r2 or c1 == c2):
                        rook[u][v] = 1
                    if ((r2 - r1) % 4, (c2 - c1) % 4) in shrik_shifts:
                        shrik[u][v] = 1

    for name, g in (("Rook_4x4", rook), ("Shrikhande", shrik)):
        for u in range(16):
            if sum(g[u]) != 6:
                raise RuntimeError(f"{name} not 6-regular")
            for v in range(u + 1, 16):
                common = sum(g[u][w] and g[v][w] for w in range(16))
                if common != 2:
                    raise RuntimeError(f"{name} failed SRG(16,6,2,2) common-neighbor count at ({u},{v})")
        triangles = sum(
            g[u][v] and g[v][w] and g[u][w]
            for u in range(16) for v in range(u + 1, 16) for w in range(v + 1, 16)
        )
        if triangles != 32:
            raise RuntimeError(f"{name} triangle count {triangles} != 32")

    pl_rk, pq_rk, ratio_rk = graph_frustration_ratio(rook)
    pl_sh, pq_sh, ratio_sh = graph_frustration_ratio(shrik)
    if ratio_rk == ratio_sh or not (ratio_rk > ratio_sh > frustration_floor(16)):
        raise RuntimeError("SRG(16,6,2,2) Rook vs Shrikhande separation failed")

    return {
        "directed_c3": {"per_I_minus_C3": p_minus_c3, "per_I_plus_C3": p_plus_c3},
        "odd_cycles": odd_cycles,
        "windmills_wd3": windmills,
        "triangle_chains": triangle_chains,
        "k4_hub_stars": k4_stars,
        "bridged_4_triangles_n12": {
            "per_L": triangle_chains[2]["per_L"],
            "per_Q": triangle_chains[2]["per_Q"],
            "phi_num": ratio_ch12.numerator,
            "phi_den": ratio_ch12.denominator,
            "phi_float": round(float(ratio_ch12), 10),
            "t3_star_phi_num": ratio_t3.numerator,
            "t3_star_phi_den": ratio_t3.denominator,
            "t3_star_phi_float": round(float(ratio_t3), 10),
            "k12_phi_float": round(float(ratio_k12), 10),
            "floor_12": f"{fl12.numerator}/{fl12.denominator}",
        },
        "srg_16_6_2_2": {
            "triangles_each": 32,
            "rook_4x4": {
                "per_L": pl_rk,
                "per_Q": pq_rk,
                "phi_num": ratio_rk.numerator,
                "phi_den": ratio_rk.denominator,
                "phi_float": round(float(ratio_rk), 12),
            },
            "shrikhande": {
                "per_L": pl_sh,
                "per_Q": pq_sh,
                "phi_num": ratio_sh.numerator,
                "phi_den": ratio_sh.denominator,
                "phi_float": round(float(ratio_sh), 12),
            },
        },
    }


# ---------------------------------------------------------------------------
# 6. Pure-Python Vector PDF Figure Generator (Zero External Libraries)
# ---------------------------------------------------------------------------

class VectorPDF:
    def __init__(self, width_pt, height_pt):
        self.w = float(width_pt)
        self.h = float(height_pt)
        self.cmds = []

    @staticmethod
    def _rgb(hex_color):
        h = hex_color.lstrip("#")
        return (int(h[0:2], 16) / 255.0, int(h[2:4], 16) / 255.0, int(h[4:6], 16) / 255.0)

    @staticmethod
    def _esc(text):
        return text.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")

    def line(self, x1, y1, x2, y2, color="#111111", lw=1.0, dash=None):
        r, g, b = self._rgb(color)
        d_cmd = f"[{dash[0]} {dash[1]}] 0 d " if dash else ""
        self.cmds.append(
            f"q {lw:.2f} w {d_cmd}{r:.3f} {g:.3f} {b:.3f} RG {x1:.2f} {y1:.2f} m {x2:.2f} {y2:.2f} l S Q"
        )

    def polyline(self, pts, color="#1f6feb", lw=1.6, dash=None):
        if len(pts) < 2:
            return
        r, g, b = self._rgb(color)
        d_cmd = f"[{dash[0]} {dash[1]}] 0 d " if dash else ""
        path = f"{pts[0][0]:.2f} {pts[0][1]:.2f} m " + " ".join(f"{x:.2f} {y:.2f} l" for x, y in pts[1:])
        self.cmds.append(f"q {lw:.2f} w 1 J 1 j {d_cmd}{r:.3f} {g:.3f} {b:.3f} RG {path} S Q")

    def circle(self, cx, cy, rad, fill_color, stroke_color=None, lw=0.7):
        r, g, b = self._rgb(fill_color)
        k = 0.55228475 * rad
        p = (
            f"{cx + rad:.2f} {cy:.2f} m "
            f"{cx + rad:.2f} {cy + k:.2f} {cx + k:.2f} {cy + rad:.2f} {cx:.2f} {cy + rad:.2f} c "
            f"{cx - k:.2f} {cy + rad:.2f} {cx - rad:.2f} {cy + k:.2f} {cx - rad:.2f} {cy:.2f} c "
            f"{cx - rad:.2f} {cy - k:.2f} {cx - k:.2f} {cy - rad:.2f} {cx:.2f} {cy - rad:.2f} c "
            f"{cx + k:.2f} {cy - rad:.2f} {cx + rad:.2f} {cy - k:.2f} {cx + rad:.2f} {cy:.2f} c"
        )
        if stroke_color:
            sr, sg, sb = self._rgb(stroke_color)
            self.cmds.append(f"q {lw:.2f} w {r:.3f} {g:.3f} {b:.3f} rg {sr:.3f} {sg:.3f} {sb:.3f} RG {p} B Q")
        else:
            self.cmds.append(f"q {r:.3f} {g:.3f} {b:.3f} rg {p} f Q")

    def text(self, x, y, s, size=8.0, color="#111111", bold=False, align="left", rotate90=False):
        r, g, b = self._rgb(color)
        font = "/F2" if bold else "/F1"
        est_w = len(s) * size * (0.53 if bold else 0.49)
        if not rotate90:
            tx = x if align == "left" else (x - 0.5 * est_w if align == "center" else x - est_w)
            self.cmds.append(
                f"q {r:.3f} {g:.3f} {b:.3f} rg BT {font} {size:.2f} Tf 1 0 0 1 {tx:.2f} {y:.2f} Tm ({self._esc(s)}) Tj ET Q"
            )
        else:
            ty = y if align == "left" else (y - 0.5 * est_w if align == "center" else y - est_w)
            self.cmds.append(
                f"q {r:.3f} {g:.3f} {b:.3f} rg BT {font} {size:.2f} Tf 0 1 -1 0 {x:.2f} {ty:.2f} Tm ({self._esc(s)}) Tj ET Q"
            )

    def save(self, out_path):
        os.makedirs(os.path.dirname(out_path), exist_ok=True)
        stream = ("\n".join(self.cmds) + "\n").encode("ascii")
        objs = [
            b"<< /Type /Catalog /Pages 2 0 R >>",
            b"<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
            (
                f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {self.w:.2f} {self.h:.2f}] "
                f"/Resources << /Font << /F1 4 0 R /F2 5 0 R >> >> /Contents 6 0 R >>"
            ).encode("ascii"),
            b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>",
            b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold >>",
            b"<< /Length " + str(len(stream)).encode("ascii") + b" >>\nstream\n" + stream + b"endstream",
        ]
        buf = bytearray(b"%PDF-1.4\n")
        offsets = [0]
        for idx, body in enumerate(objs, start=1):
            offsets.append(len(buf))
            buf.extend(f"{idx} 0 obj\n".encode("ascii"))
            buf.extend(body)
            buf.extend(b"\nendobj\n")
        xref_pos = len(buf)
        buf.extend(f"xref\n0 {len(objs) + 1}\n".encode("ascii"))
        buf.extend(b"0000000000 65535 f \n")
        for off in offsets[1:]:
            buf.extend(f"{off:010d} 00000 n \n".encode("ascii"))
        buf.extend(
            f"trailer\n<< /Size {len(objs) + 1} /Root 1 0 R >>\nstartxref\n{xref_pos}\n%%EOF\n".encode("ascii")
        )
        with open(out_path, "wb") as fh:
            fh.write(buf)


def draw_figure(cliques, census, witnesses, out_pdf):
    """Draw two-panel summary figure of Conjecture 1.1, connected phase transition,
    and n = 4 / bowtie continuous weighted slices.
    """
    pdf = VectorPDF(512, 214)
    INK = "#111827"
    MUTED = "#6b7280"
    GRID = "#e5e7eb"
    BLUE = "#1d4ed8"
    ORANGE = "#d97706"
    TEAL = "#0f766e"
    CRIMSON = "#be123c"
    PURPLE = "#7c3aed"

    # Panel A: Frustration floor f(n) vs single clique Phi(K_n) and connected phase transition
    ax_x, ax_y, ax_w, ax_h = 46, 38, 204, 146
    pdf.text(ax_x - 4, ax_y + ax_h + 12, "a  Global floor f(n), K_n, and connected crossing", size=8.3, bold=True)
    for nv in range(2, 13, 2):
        px = ax_x + ((nv - 2.0) / 10.0) * ax_w
        pdf.line(px, ax_y, px, ax_y + ax_h, color=GRID, lw=0.6)
        pdf.text(px, ax_y - 11, str(nv), size=7.0, color=MUTED, align="center")
    ymin, ymax = 0.25, 1.05
    for yv in [0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0]:
        py = ax_y + ((yv - ymin) / (ymax - ymin)) * ax_h
        pdf.line(ax_x, py, ax_x + ax_w, py, color=GRID, lw=0.6)
        pdf.text(ax_x - 4, py - 2.5, f"{yv:.1f}", size=6.8, color=MUTED, align="right")

    pdf.line(ax_x, ax_y, ax_x + ax_w, ax_y, color=MUTED, lw=0.8)
    pdf.line(ax_x, ax_y, ax_x, ax_y + ax_h, color=MUTED, lw=0.8)
    pdf.text(ax_x + 0.5 * ax_w, ax_y - 24, "Vertex count n", size=7.5, align="center")
    pdf.text(ax_x - 31, ax_y + 0.5 * ax_h, "Laplacian permanent ratio Phi(G)", size=7.4, align="center", rotate90=True)

    # Exponential envelope (3/4)^(n/3)
    env_pts = []
    for k in range(101):
        nf = 2.0 + 0.1 * k
        vf = (0.75) ** (nf / 3.0)
        env_pts.append((ax_x + ((nf - 2.0) / 10.0) * ax_w, ax_y + ((vf - ymin) / (ymax - ymin)) * ax_h))
    pdf.polyline(env_pts, color=MUTED, lw=1.0, dash=(3, 2))

    # Single clique Phi(K_n) and floor f(n)
    kn_pts = []
    fl_pts = []
    for row in cliques:
        px = ax_x + ((row["n"] - 2.0) / 10.0) * ax_w
        py_k = ax_y + ((row["phi_float"] - ymin) / (ymax - ymin)) * ax_h
        py_f = ax_y + ((row["floor_float"] - ymin) / (ymax - ymin)) * ax_h
        kn_pts.append((px, py_k))
        fl_pts.append((px, py_f))
    pdf.polyline(kn_pts, color=ORANGE, lw=1.5)
    pdf.polyline(fl_pts, color=BLUE, lw=1.7)
    for px, py_k in kn_pts:
        pdf.circle(px, py_k, 2.1, ORANGE, "#ffffff", lw=0.6)
    for px, py_f in fl_pts:
        pdf.circle(px, py_f, 2.3, BLUE, "#ffffff", lw=0.6)

    # Second-smallest non-isomorphic values for n=3..8
    for row in census:
        if row["second_phi_num"] is not None:
            v2 = row["second_phi_num"] / row["second_phi_den"]
            px = ax_x + ((row["n"] - 2.0) / 10.0) * ax_w
            py2 = ax_y + ((v2 - ymin) / (ymax - ymin)) * ax_h
            pdf.circle(px, py2, 1.9, TEAL)

    # Connected K_4-hub stars T_2^(4) (n=8: K_4---K_4, exact connected min) and T_3^(4) (n=12),
    # plus G_12^chain (n=12)
    t2_v = witnesses["k4_hub_stars"][1]["phi_float"]
    t3_v = witnesses["k4_hub_stars"][2]["phi_float"]
    px8 = ax_x + ((8.0 - 2.0) / 10.0) * ax_w
    py8_c = ax_y + ((t2_v - ymin) / (ymax - ymin)) * ax_h
    px12 = ax_x + ax_w
    py12_t3 = ax_y + ((t3_v - ymin) / (ymax - ymin)) * ax_h
    pdf.line(px8, py8_c, px12, py12_t3, color=CRIMSON, lw=1.2, dash=(2, 2))
    pdf.circle(px8, py8_c, 2.5, CRIMSON, "#ffffff", lw=0.6)
    pdf.circle(px12, py12_t3, 2.5, CRIMSON, "#ffffff", lw=0.6)

    ch12 = witnesses["bridged_4_triangles_n12"]["phi_float"]
    py12_ch = ax_y + ((ch12 - ymin) / (ymax - ymin)) * ax_h
    pdf.circle(px12, py12_ch, 2.4, PURPLE, "#ffffff", lw=0.6)

    leg_a = [
        (ORANGE, None, "Single clique Phi(K_n)"),
        (BLUE, None, "Conjectured floor f(n)"),
        (TEAL, None, "2nd smallest simple graph (n<=8)"),
        (CRIMSON, (2, 2), "Connected K_4-stars T_2^(4), T_3^(4)"),
        (PURPLE, None, "Connected 4-triangle chain (n=12)"),
        (MUTED, (3, 2), "Envelope (3/4)^(n/3)"),
    ]
    for idx, (col, dsh, lbl) in enumerate(leg_a):
        ly = ax_y + ax_h - 11 - idx * 9.0
        pdf.line(ax_x + 70, ly + 2.2, ax_x + 82, ly + 2.2, color=col, lw=1.5, dash=dsh)
        pdf.text(ax_x + 85, ly, lbl, size=5.9, color=INK)

    # Panel B: Continuous weighted slices on n = 4 (C_4 -> K_4 vs K_4-e) & n = 5 bowtie invariance
    bx_x, bx_y, bx_w, bx_h = 294, 38, 202, 146
    pdf.text(bx_x - 4, bx_y + bx_h + 12, "b  Weighted slices: n=4 chords vs. bowtie Wd(3,2)", size=8.3, bold=True)
    for tv in [0.0, 0.5, 1.0, 1.5, 2.0]:
        px = bx_x + (tv / 2.0) * bx_w
        pdf.line(px, bx_y, px, bx_y + bx_h, color=GRID, lw=0.6)
        pdf.text(px, bx_y - 11, f"{tv:.1f}", size=7.0, color=MUTED, align="center")
    ymin_b, ymax_b = 0.70, 1.02
    for yv in [0.75, 0.80, 0.85, 0.90, 0.95, 1.00]:
        py = bx_y + ((yv - ymin_b) / (ymax_b - ymin_b)) * bx_h
        pdf.line(bx_x, py, bx_x + bx_w, py, color=GRID, lw=0.6)
        pdf.text(bx_x - 4, py - 2.5, f"{yv:.2f}", size=6.8, color=MUTED, align="right")

    py_floor4 = bx_y + (((5.0 / 7.0) - ymin_b) / (ymax_b - ymin_b)) * bx_h
    pdf.line(bx_x, py_floor4, bx_x + bx_w, py_floor4, color=CRIMSON, lw=0.9, dash=(3, 2))
    pdf.text(bx_x + bx_w - 3, py_floor4 + 3.5, "f(4) = 5/7 = 0.7143", size=6.2, color=CRIMSON, align="right")

    # Bowtie / windmill constant line Phi = 3/4 across all t > 0
    py_bow = bx_y + ((0.75 - ymin_b) / (ymax_b - ymin_b)) * bx_h
    pdf.line(bx_x + 2, py_bow, bx_x + bx_w, py_bow, color=PURPLE, lw=1.4)

    pdf.line(bx_x, bx_y, bx_x + bx_w, bx_y, color=MUTED, lw=0.8)
    pdf.line(bx_x, bx_y, bx_x, bx_y + bx_h, color=MUTED, lw=0.8)
    pdf.text(bx_x + 0.5 * bx_w, bx_y - 24, "Weight parameter t >= 0", size=7.5, align="center")
    pdf.text(bx_x - 32, bx_y + 0.5 * bx_h, "Frustration ratio Phi(G_t)", size=7.4, align="center", rotate90=True)

    pts_sym = []
    pts_one = []
    for k in range(101):
        t = 0.02 * k
        for pts_list, aw, xw in ((pts_sym, t, t), (pts_one, t, 0.0)):
            w4 = [
                [0.0, aw, 1.0, 1.0],
                [aw, 0.0, 1.0, 1.0],
                [1.0, 1.0, 0.0, xw],
                [1.0, 1.0, xw, 0.0],
            ]
            d = [sum(r) for r in w4]
            pl, pq = 0.0, 0.0
            for perm in itertools.permutations(range(4)):
                ml, mq = 1.0, 1.0
                for i in range(4):
                    j = perm[i]
                    ml *= (d[i] if i == j else -w4[i][j])
                    mq *= (d[i] if i == j else w4[i][j])
                pl += ml
                pq += mq
            rv = pl / pq
            px = bx_x + (t / 2.0) * bx_w
            py = bx_y + ((rv - ymin_b) / (ymax_b - ymin_b)) * bx_h
            pts_list.append((px, py))

    pdf.polyline(pts_sym, color=BLUE, lw=1.7)
    pdf.polyline(pts_one, color=TEAL, lw=1.5)
    px_t1 = bx_x + 0.5 * bx_w
    pdf.circle(px_t1, py_floor4, 2.7, BLUE, "#ffffff", lw=0.6)
    py_diam = bx_y + (((15.0 / 19.0) - ymin_b) / (ymax_b - ymin_b)) * bx_h
    pdf.circle(px_t1, py_diam, 2.5, TEAL, "#ffffff", lw=0.6)

    leg_b = [
        (BLUE, "n=4 both chords a=x=t (min 5/7 at t=1)"),
        (TEAL, "n=4 one chord a=t, x=0 (15/19 at t=1)"),
        (PURPLE, "Blade-weighted Wd(3,m; 1,t): Phi = 3/4"),
    ]
    for idx, (col, lbl) in enumerate(leg_b):
        ly = bx_y + bx_h - 12 - idx * 9.5
        pdf.line(bx_x + 12, ly + 2.2, bx_x + 24, ly + 2.2, color=col, lw=1.6)
        pdf.text(bx_x + 27, ly, lbl, size=5.9, color=INK)

    pdf.save(out_pdf)


# ---------------------------------------------------------------------------
# 7. Lean Source Hygiene, Certificate & SHA-256 Manifest Verification
# ---------------------------------------------------------------------------

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def resolve_anc_dir():
    here = os.path.dirname(os.path.abspath(__file__))
    if os.path.basename(here) == "anc":
        return here
    cand = os.path.join(os.getcwd(), "anc")
    if os.path.isdir(cand):
        return cand
    return here


def verify_lean_hygiene(anc_dir):
    """Ensure Lean files are strict 7-bit ASCII and free of unfinished proof markers."""
    forbidden = "sor" + "ry"
    lean_files = [
        os.path.join(anc_dir, "lean", "LaplacianFrustration.lean"),
        os.path.join(anc_dir, "lean", "LaplacianFrustration", "Basic.lean"),
        os.path.join(anc_dir, "lean", "AxiomAudit.lean"),
    ]
    checked = 0
    for lf in lean_files:
        if not os.path.isfile(lf):
            raise RuntimeError(f"missing Lean file: {lf}")
        raw = open(lf, "rb").read()
        if any(b > 126 and b not in (9, 10, 13) for b in raw):
            raise RuntimeError(f"non-ASCII byte in {lf}")
        txt = raw.decode("ascii")
        if forbidden in txt.lower():
            raise RuntimeError(f"unfinished marker found in {lf}")
        checked += 1
    audit_out = os.path.join(anc_dir, "lean", "AxiomAudit-output.txt")
    if os.path.isfile(audit_out):
        atxt = open(audit_out, encoding="ascii").read()
        if forbidden in atxt.lower() or "ofReduceBool" in atxt or "trustCompiler" in atxt:
            raise RuntimeError("disallowed axiom reported in AxiomAudit-output.txt")
    return checked


def build_manifest_text(anc_dir):
    tracked = [
        "certificate_frustration.json",
        "lean/LaplacianFrustration/Basic.lean",
        "lean/AxiomAudit.lean",
        "lean/AxiomAudit-output.txt",
    ]
    lines = []
    for rel in tracked:
        full = os.path.join(anc_dir, rel)
        if not os.path.isfile(full):
            raise RuntimeError(f"missing tracked artifact for manifest: {rel}")
        lines.append(f"{sha256_file(full)}  {rel}")
    return "\n".join(lines) + "\n"


def main(write_mode=False):
    anc_dir = resolve_anc_dir()
    paper_root = os.path.dirname(anc_dir)

    lean_checked = verify_lean_hygiene(anc_dir)
    cliques = verify_cliques_up_to_12()
    census = verify_census_up_to_8()
    symbolic = verify_symbolic_identities()
    witnesses = verify_special_witnesses()

    cert = {
        "conjecture": "Laplacian permanent frustration conjecture (Conjecture 1.1)",
        "cliques_n2_to_12": cliques,
        "orbit_certified_census_n2_to_8": census,
        "symbolic_z_polynomial_checks": symbolic,
        "special_witnesses": witnesses,
        "lean_files_hygiene_checked": lean_checked,
    }
    cert_json = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    cert_path = os.path.join(anc_dir, "certificate_frustration.json")
    manifest_path = os.path.join(anc_dir, "MANIFEST.sha256.txt")

    if write_mode:
        with open(cert_path, "w", encoding="ascii") as fh:
            fh.write(cert_json)
        fig_dir = os.path.join(paper_root, "draft", "figures")
        if os.path.isdir(os.path.join(paper_root, "draft")) or not os.path.exists(os.path.join(paper_root, "figures")):
            draw_figure(cliques, census, witnesses, os.path.join(fig_dir, "fig1_frustration_spectrum.pdf"))
        manifest_txt = build_manifest_text(anc_dir)
        with open(manifest_path, "w", encoding="ascii") as fh:
            fh.write(manifest_txt)
    else:
        if not os.path.isfile(cert_path):
            raise RuntimeError("missing anc/certificate_frustration.json (run with --write first)")
        committed_cert = open(cert_path, encoding="ascii").read()
        if committed_cert != cert_json:
            raise RuntimeError("anc/certificate_frustration.json mismatch against live recomputation")
        if not os.path.isfile(manifest_path):
            raise RuntimeError("missing anc/MANIFEST.sha256.txt (run with --write first)")
        committed_manifest = open(manifest_path, encoding="ascii").read()
        live_manifest = build_manifest_text(anc_dir)
        if committed_manifest != live_manifest:
            raise RuntimeError("anc/MANIFEST.sha256.txt digest mismatch")

    tot_no_iso_cls = sum(r["no_isolate_classes"] for r in census)
    tot_no_iso_lbl = sum(r["no_isolate_labeled_graphs"] for r in census)
    tot_lbl = sum(r["total_labeled_graphs"] for r in census)
    rk = witnesses["srg_16_6_2_2"]["rook_4x4"]
    sh = witnesses["srg_16_6_2_2"]["shrikhande"]
    ch = witnesses["bridged_4_triangles_n12"]
    n8_row = census[-1]

    print("Laplacian Permanent Frustration Verification Suite: ALL CHECKS PASSED")
    print("  1. Cliques K_2..K_12 (Ryser == closed form): Phi(K_3)=3/4, Phi(K_4)=5/7, Phi(K_5)=185/276, Phi(K_6)=279/437 > 9/16")
    print(f"  2. Orbit-certified census 2 <= n <= 8: {tot_no_iso_cls:,} no-isolate classes ({tot_no_iso_lbl:,} / {tot_lbl:,} labeled graphs), 0 violations")
    print(f"  3. Symbolic Z-polynomial checks: n=3 SOS, weighted bowtie 3/4 invariance, n=4 Artin SOS, Hilbert duals Lambda_4={symbolic['hilbert_dual_value_on_p4']}, Lambda_5={symbolic['n5_hilbert_dual']['hilbert_dual_value_on_p5']}")
    print(f"  4. Connected crossing at n=8 & n=12: min_conn(8) = {n8_row['connected_min_phi_num']}/{n8_row['connected_min_phi_den']} < Phi(K_8); T_3^(4) = {ch['t3_star_phi_num']}/{ch['t3_star_phi_den']} < chain_12 = {ch['phi_num']}/{ch['phi_den']} < Phi(K_12)")
    print(f"  5. Cospectral SRG(16,6,2,2) separation: Phi(Rook_4x4) = {rk['phi_float']:.10f} != Phi(Shrikhande) = {sh['phi_float']:.10f}")
    print(f"  6. Certificate & SHA-256 manifest ({'regenerated' if write_mode else 'verified read-only'}): OK")


if __name__ == "__main__":
    if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1] != "--write"):
        sys.exit("Usage: python3 anc/verify_laplacian_frustration.py [--write]")
    main(write_mode=(len(sys.argv) == 2 and sys.argv[1] == "--write"))
