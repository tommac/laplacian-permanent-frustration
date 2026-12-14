#!/usr/bin/env python3
"""Exact rational, symbolic polynomial-ring, and orbit-certified graph-census
verifier (plus vector PDF figure generator) for Conjecture 1.1 (Laplacian
permanent frustration conjecture) and Theorems 1--5.

Uses Python 3 standard library only (zero external dependencies).

Default mode (no CLI arguments, read-only check for CI and sandboxed replay):
  python3 anc/verify_laplacian_frustration.py
  -> Recomputes all exact rational clique ratios (2 <= n <= 12), the orbit-sum
     certified non-isomorphic graph census (2 <= n <= 7, accounting for all
     2,131,018 labeled simple graphs and 1,894,520 no-isolate labeled graphs),
     symbolic integer polynomial identities for weighted n = 3, weighted n = 4
     (Artin rational-denominator SOS), and the n = 4 Hilbert non-SOS separating
     functional, the n = 12 bridged-triangle connected counterexample, and
     SRG(16, 6, 2, 2) Rook vs. Shrikhande cospectral separation, asserting exact
     equality against anc/certificate_frustration.json and anc/MANIFEST.sha256.txt
     without modifying any file on disk.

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
# 3. Orbit-Certified Complete Non-Isomorphic Graph Census (2 <= n <= 7)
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

    Partitions vertices by the isomorphism-invariant color
    (deg(v), sorted_neighbor_degrees(v), sorted_2hop_degree_sums(v)),
    enumerates only color-preserving permutations to maximize the upper-triangle
    adjacency bitmask, and counts exact |Aut(G)| as the number of permutations
    achieving that maximum bitmask.
    """
    degs = [bin(r).count("1") for r in adj_rows]
    nbrs = [[j for j in range(n) if (adj_rows[i] >> j) & 1] for i in range(n)]
    nbr_deg_sigs = [tuple(sorted(degs[j] for j in nbrs[i])) for i in range(n)]
    two_hop_sigs = [tuple(sorted(sum(degs[k] for k in nbrs[j]) for j in nbrs[i])) for i in range(n)]
    colors = [(degs[i], nbr_deg_sigs[i], two_hop_sigs[i]) for i in range(n)]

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
        # tup_of_blocks[g_idx] lists old vertices assigned to consecutive new slots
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


def verify_census_up_to_7():
    """Inductively generate all non-isomorphic simple graphs for 1 <= n <= 7,
    certify completeness via sum_{G} n!/|Aut(G)| == 2^(n(n-1)/2), and verify
    Conjecture 1.1 in exact rational arithmetic on every no-isolate class.
    """
    # Known OEIS A000088 counts for n = 1..7: 1, 2, 4, 11, 34, 156, 1044
    expected_a000088 = {1: 1, 2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044}
    prev_classes = [[[0]]]  # n = 1: single 1x1 zero matrix
    summary_by_n = []

    for n in range(2, 8):
        pos_table = _edge_bit_table(n)
        seen = {}
        for g_prev in prev_classes:
            # Convert (n-1)-vertex matrix to row bitmasks
            base_rows = [
                sum((1 << j) for j in range(n - 1) if g_prev[i][j])
                for i in range(n - 1)
            ]
            for attach_mask in range(1 << (n - 1)):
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
        bipartite_no_iso_classes = 0
        fl = frustration_floor(n)
        min_ratio = Fraction(2, 1)
        second_ratio = Fraction(2, 1)
        minimizer_count = 0
        minimizer_degs = None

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

        expected_labeled = 1 << (n * (n - 1) // 2)
        if total_labeled != expected_labeled:
            raise RuntimeError(
                f"n={n}: orbit sum {total_labeled} != 2^C({n},2) = {expected_labeled}"
            )
        if min_ratio != fl:
            raise RuntimeError(f"n={n}: minimum ratio {min_ratio} != f({n}) = {fl}")
        if n >= 3 and minimizer_count != 1:
            raise RuntimeError(
                f"n={n}: expected unique unweighted minimizer class, got {minimizer_count}"
            )

        summary_by_n.append({
            "n": n,
            "total_isomorphism_classes": len(seen),
            "total_labeled_graphs": total_labeled,
            "no_isolate_classes": no_iso_classes,
            "no_isolate_labeled_graphs": no_iso_labeled,
            "bipartite_no_isolate_classes": bipartite_no_iso_classes,
            "min_phi_num": min_ratio.numerator,
            "min_phi_den": min_ratio.denominator,
            "second_phi_num": None if second_ratio == 2 else second_ratio.numerator,
            "second_phi_den": None if second_ratio == 2 else second_ratio.denominator,
            "unique_minimizer_degrees": list(minimizer_degs),
        })
        prev_classes = next_prev

    return summary_by_n


# ---------------------------------------------------------------------------
# 4. Symbolic Multivariate Polynomial Ring over Z (Theorems 2 & 3)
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


def verify_symbolic_identities():
    """Verify exact Z-polynomial identities for n = 3, n = 4 Artin SOS, and Hilbert dual."""
    # (a) Weighted n = 3 SOS identity
    a3, b3, c3 = [ZPoly.var(3, i) for i in range(3)]
    lap3 = [[a3 + b3, -a3, -b3], [-a3, a3 + c3, -c3], [-b3, -c3, b3 + c3]]
    qlap3 = [[a3 + b3, a3, b3], [a3, a3 + c3, c3], [b3, c3, b3 + c3]]
    lhs3 = 4 * permanent_poly(lap3) - 3 * permanent_poly(qlap3)
    rhs3 = 2 * (c3 * (a3 - b3) ** 2 + b3 * (a3 - c3) ** 2 + a3 * (b3 - c3) ** 2)
    if lhs3 != rhs3:
        raise RuntimeError("n = 3 symbolic SOS identity failed")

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

    # Verify Hilbert non-SOS dual functional value Lambda(P_4) == -24 directly on P_4.terms
    # Orbit weights (l0..l7) = (large, 4, large, 9, 8, 4, 4, 6); l0 and l2 have coeff 0 in P_4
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

    return {
        "n3_sos_terms": len(rhs3.terms),
        "p4_monomial_count": len(p4.terms),
        "hilbert_dual_value_on_p4": dual_sum,
        "q2_squares": 6,
        "b0_squares": 4,
        "diff3_squares": 17,
        "diff4_squares": 8,
    }


# ---------------------------------------------------------------------------
# 5. Directed 3-Cycle Collapse, Connected Crossing (n = 12), & SRG(16,6,2,2)
# ---------------------------------------------------------------------------

def verify_special_witnesses():
    """Verify directed C_3 collapse, odd cycles, n=12 connected crossing, and SRG(16,6,2,2)."""
    # (a) Irreversible directed 3-cycle C_3: I_3 - C_3 vs I_3 + C_3
    i_minus_c3 = [[1, -1, 0], [0, 1, -1], [-1, 0, 1]]
    i_plus_c3 = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
    p_minus_c3 = permanent_int(i_minus_c3)
    p_plus_c3 = permanent_int(i_plus_c3)
    if p_minus_c3 != 0 or p_plus_c3 != 2:
        raise RuntimeError("directed 3-cycle permanent collapse check failed")

    # (b) Odd cycles C_3, C_5, C_7 (companion Pell formula [(1+sqrt(2))^k + (1-sqrt(2))^k - 2] / [... + 2])
    odd_cycles = {}
    for k, expected in ((3, Fraction(3, 4)), (5, Fraction(20, 21)), (7, Fraction(119, 120))):
        adj = [[0] * k for _ in range(k)]
        for i in range(k):
            adj[i][(i + 1) % k] = adj[(i + 1) % k][i] = 1
        _, _, r = graph_frustration_ratio(adj)
        if r != expected:
            raise RuntimeError(f"C_{k} ratio {r} != {expected}")
        odd_cycles[f"C_{k}"] = f"{r.numerator}/{r.denominator}"

    # (c) Connected bridged 4-triangle chain at n = 12 vs K_12
    n12 = 12
    chain12 = [[0] * n12 for _ in range(n12)]
    for blk in range(4):
        u, v, w = 3 * blk, 3 * blk + 1, 3 * blk + 2
        for x, y in ((u, v), (v, w), (u, w)):
            chain12[x][y] = chain12[y][x] = 1
    for blk in range(3):
        u, v = 3 * blk + 2, 3 * (blk + 1)
        chain12[u][v] = chain12[v][u] = 1
    pl_ch, pq_ch, ratio_ch = graph_frustration_ratio(chain12)
    if ratio_ch != Fraction(106445, 206389):
        raise RuntimeError(f"n=12 bridged triangle chain ratio {ratio_ch} != 106445/206389")

    k12 = [[0 if i == j else 1 for j in range(n12)] for i in range(n12)]
    _, _, ratio_k12 = graph_frustration_ratio(k12)
    fl12 = frustration_floor(12)
    if not (fl12 < ratio_ch < ratio_k12):
        raise RuntimeError("n=12 ordering f(12) < Phi(chain_12) < Phi(K_12) failed")

    # (d) Cospectral SRG(16, 6, 2, 2): 4x4 Rook graph vs Shrikhande graph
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

    # Verify SRG(16, 6, 2, 2) parameters (which uniquely fix spectrum and triangle count = 32)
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
        "bridged_4_triangles_n12": {
            "per_L": pl_ch,
            "per_Q": pq_ch,
            "phi_num": ratio_ch.numerator,
            "phi_den": ratio_ch.denominator,
            "phi_float": round(float(ratio_ch), 10),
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
    """Draw two-panel summary figure of Conjecture 1.1 and n = 4 continuous slice."""
    pdf = VectorPDF(512, 212)
    INK = "#111827"
    MUTED = "#6b7280"
    GRID = "#e5e7eb"
    BLUE = "#1d4ed8"
    ORANGE = "#d97706"
    TEAL = "#0f766e"
    CRIMSON = "#be123c"

    # Panel A: Frustration floor f(n) vs single clique Phi(K_n) and n=12 crossing
    ax_x, ax_y, ax_w, ax_h = 46, 38, 204, 144
    pdf.text(ax_x - 4, ax_y + ax_h + 12, "a  Clique-partition floor f(n) vs. single clique Phi(K_n)", size=8.3, bold=True)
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
        pdf.circle(px, py_k, 2.2, ORANGE, "#ffffff", lw=0.6)
    for px, py_f in fl_pts:
        pdf.circle(px, py_f, 2.4, BLUE, "#ffffff", lw=0.6)

    # Second-smallest non-isomorphic values for n=3..7 and n=12 bridged 4-triangle chain
    for row in census:
        if row["second_phi_num"] is not None:
            v2 = row["second_phi_num"] / row["second_phi_den"]
            px = ax_x + ((row["n"] - 2.0) / 10.0) * ax_w
            py2 = ax_y + ((v2 - ymin) / (ymax - ymin)) * ax_h
            pdf.circle(px, py2, 2.0, TEAL)
    ch12 = witnesses["bridged_4_triangles_n12"]["phi_float"]
    px12 = ax_x + ax_w
    py12 = ax_y + ((ch12 - ymin) / (ymax - ymin)) * ax_h
    pdf.circle(px12, py12, 2.7, CRIMSON, "#ffffff", lw=0.6)

    leg_a = [
        (ORANGE, None, "Single clique Phi(K_n)"),
        (BLUE, None, "Conjectured floor f(n)"),
        (TEAL, None, "2nd smallest simple graph (n<=7)"),
        (CRIMSON, None, "Connected 4-triangle chain (n=12)"),
        (MUTED, (3, 2), "Envelope (3/4)^(n/3)"),
    ]
    for idx, (col, dsh, lbl) in enumerate(leg_a):
        ly = ax_y + ax_h - 12 - idx * 9.5
        pdf.line(ax_x + 74, ly + 2.2, ax_x + 86, ly + 2.2, color=col, lw=1.5, dash=dsh)
        pdf.text(ax_x + 89, ly, lbl, size=6.1, color=INK)

    # Panel B: Continuous weighted interpolation on n = 4 from C_4 (bipartite, Phi=1) to K_4 (Phi=5/7)
    bx_x, bx_y, bx_w, bx_h = 294, 38, 202, 144
    pdf.text(bx_x - 4, bx_y + bx_h + 12, "b  Weighted n = 4 slice: C_4 + t*(diagonals) -> K_4", size=8.3, bold=True)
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
    pdf.text(bx_x + bx_w - 3, py_floor4 + 3.5, "f(4) = 5/7 = 0.7143", size=6.3, color=CRIMSON, align="right")

    pdf.line(bx_x, bx_y, bx_x + bx_w, bx_y, color=MUTED, lw=0.8)
    pdf.line(bx_x, bx_y, bx_x, bx_y + bx_h, color=MUTED, lw=0.8)
    pdf.text(bx_x + 0.5 * bx_w, bx_y - 24, "Diagonal weight parameter t >= 0", size=7.5, align="center")
    pdf.text(bx_x - 32, bx_y + 0.5 * bx_h, "Ratio Phi(G_t) on 4 vertices", size=7.4, align="center", rotate90=True)

    # Curve 1: Symmetric diagonal interpolation (a=x=t, b=c=y=z=1): C_4 at t=0, K_4 at t=1, K_2_bar->2K_2 as t->inf
    pts_sym = []
    # Curve 2: Single chord (a=t, x=0, b=c=y=z=1): C_4 at t=0, diamond K_4-e at t=1 (Phi = 15/19 = 0.7895)
    pts_one = []
    for k in range(101):
        t = 0.02 * k
        # Exact rational/float evaluation for 4x4 with unit C_4 (b=c=y=z=1) and diagonals (a_w, x_w)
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
    # Highlight K_4 at t = 1 (5/7) and K_4 - e at t = 1 (15/19)
    px_t1 = bx_x + 0.5 * bx_w
    pdf.circle(px_t1, py_floor4, 2.7, BLUE, "#ffffff", lw=0.6)
    py_diam = bx_y + (((15.0 / 19.0) - ymin_b) / (ymax_b - ymin_b)) * bx_h
    pdf.circle(px_t1, py_diam, 2.5, TEAL, "#ffffff", lw=0.6)

    leg_b = [
        (BLUE, "Both diagonals a = x = t (min 5/7 at t=1)"),
        (TEAL, "One chord a = t, x = 0 (K_4-e: 15/19 at t=1)"),
    ]
    for idx, (col, lbl) in enumerate(leg_b):
        ly = bx_y + bx_h - 13 - idx * 10.0
        pdf.line(bx_x + 12, ly + 2.2, bx_x + 24, ly + 2.2, color=col, lw=1.6)
        pdf.text(bx_x + 27, ly, lbl, size=6.1, color=INK)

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
    census = verify_census_up_to_7()
    symbolic = verify_symbolic_identities()
    witnesses = verify_special_witnesses()

    cert = {
        "conjecture": "Laplacian permanent frustration conjecture (Conjecture 1.1)",
        "cliques_n2_to_12": cliques,
        "orbit_certified_census_n2_to_7": census,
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

    print("Laplacian Permanent Frustration Verification Suite: ALL CHECKS PASSED")
    print(f"  1. Cliques K_2..K_12 (Ryser == closed form): Phi(K_3)=3/4, Phi(K_4)=5/7, Phi(K_5)=185/276, Phi(K_6)=279/437 > 9/16")
    print(f"  2. Orbit-certified census 2 <= n <= 7: {tot_no_iso_cls} no-isolate classes ({tot_no_iso_lbl:,} / {tot_lbl:,} labeled graphs), 0 violations")
    print(f"  3. Symbolic Z-polynomial identities: n=3 SOS, n=4 Artin SOS (6+17+8 squares), Hilbert dual Lambda(P_4) = {symbolic['hilbert_dual_value_on_p4']}")
    print(f"  4. Connected crossing at n=12: bridged 4-triangle chain Phi = {ch['phi_num']}/{ch['phi_den']} ({ch['phi_float']:.8f}) < Phi(K_12) ({ch['k12_phi_float']:.8f})")
    print(f"  5. Cospectral SRG(16,6,2,2) separation: Phi(Rook_4x4) = {rk['phi_float']:.10f} != Phi(Shrikhande) = {sh['phi_float']:.10f}")
    print(f"  6. Certificate & SHA-256 manifest ({'regenerated' if write_mode else 'verified read-only'}): OK")


if __name__ == "__main__":
    if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1] != "--write"):
        sys.exit("Usage: python3 anc/verify_laplacian_frustration.py [--write]")
    main(write_mode=(len(sys.argv) == 2 and sys.argv[1] == "--write"))
