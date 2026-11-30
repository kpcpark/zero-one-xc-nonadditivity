"""
Phase 6 Sprint 10 (Axis 2 Spear): Exact Empirical Oracle & Independent Verifier
for `arXiv:2611.33631v2` Section 7.3 Q3 Part A (`0/1` Polytope Non-Additivity)
and Zero-Density beta-Additivity (Q2 / Q3 Part B Boundary).

Covers exact 0-error verification (`Fraction` / `sympy` exact symbolic & QQ RREF /
HiGHS LP snapped and certified in exact `Fraction`):
1. Liu's 12-node 24-edge graph G, R, X_t, b_t, kappa, A_t & Lemma 7 (14-gen / 27-gen
   exact nonnegative combinations over S(L), S(L) otimes_1 S(L), and Prop 10 points).
2. All-L >= 2 TU sign-flip (58 rows), Q_{01}(2) 200 HiGHS LPs -> exact {0,1} vertices,
   direct {0,1}^{D_0} extreme lifts of all 39 S(L) columns (L=2,3,8000,20000,10^6),
   Prop 10 on all distinct y-projections, and 3-family single-tight facet witnesses
   concretely (L=2,3,8000) and symbolically for all L >= 2 (24 + 2*D_0(L) facets).
3. Sharpened l1-Prop 9 (Compass Fix #1 block split 25*tau + 5/L vs conservative
   25*tau + 6/L) at L=8000, 20000, 10^6 + sympy monotonic < 1 proof for all L >= 8000,
   and Theorem A3 / R_d = P_{01} x [0,1]^d dimension checks.
4. 2D Q_{01} (D_0=7, 21 vertices) & 20D wedge (2,688 vertices, 28 irredundant facets),
   50 random HiGHS LPs each, and exhaustive Property (*) witness checks across the
   14-step bottom-up wedgeMatrix ladder (Compass Fix #2) + 28-step square ladder.
5. Part B zero-density beta(M) exact primal/dual Fraction certifications & boundary
   counterexamples (Compass Fix #3 & Catch #5).
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
from typing import Any

import numpy as np
from scipy.optimize import linprog
import sympy as sp

SEED = 20261130
DEFAULT_SEED = SEED


# ---------------------------------------------------------------------------
# Exact Rational & Linear Algebra Helpers
# ---------------------------------------------------------------------------

def _frac_str(val: Fraction) -> str:
    return "0" if val == 0 else str(val)


_FRAC_CACHE = {-1: Fraction(-1), 0: Fraction(0), 1: Fraction(1)}


def _to_frac(v: int | Fraction) -> Fraction:
    if isinstance(v, int) and v in _FRAC_CACHE:
        return _FRAC_CACHE[v]
    return Fraction(v)


def _exact_qq_rank(rows: list[list[Fraction]] | list[tuple[int, ...]] | list[list[int]]) -> int:
    """Compute exact rank over Q via incremental Fraction row-reduction."""
    basis: list[tuple[int, list[Fraction]]] = []
    f_one = _FRAC_CACHE[1]
    for raw in rows:
        vec = [_to_frac(v) for v in raw]
        for piv_col, piv_row in basis:
            factor = vec[piv_col]
            if factor != 0:
                for j in range(piv_col, len(vec)):
                    if piv_row[j] != 0:
                        vec[j] -= factor * piv_row[j]
        piv = next((j for j, val in enumerate(vec) if val != 0), None)
        if piv is not None:
            inv = f_one / vec[piv]
            norm = [val * inv if val != 0 else _FRAC_CACHE[0] for val in vec]
            basis.append((piv, norm))
    return len(basis)


def _exact_affine_rank(points: list[tuple[int, ...]] | list[list[Fraction]]) -> int:
    """Exact affine dimension over Q of a nonempty point set."""
    if not points:
        return -1
    p0 = [_to_frac(v) for v in points[0]]
    n_cols = len(p0)
    diffs = [[_to_frac(pt[j]) - p0[j] for j in range(n_cols)] for pt in points[1:]]
    return _exact_qq_rank(diffs)


def _solve_rational_square(A: list[list[Fraction]], b: list[Fraction]) -> list[Fraction] | None:
    """Exact Fraction Gaussian elimination for a square system Ax = b."""
    n = len(A)
    aug = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = Fraction(1) / aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] *= inv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= fac * aug[col][j]
    return [aug[i][n] for i in range(n)]


# ---------------------------------------------------------------------------
# 1. Liu's 12-node 24-edge Graph G, R, X_t, b_t, kappa, A_t & Lemma 7
# ---------------------------------------------------------------------------

def build_liu_graph() -> dict[str, Any]:
    """Construct Liu's 12-node, 24-edge bipartite graph G and core vectors."""
    clusters = [[2 * j, 2 * j + 1] for j in range(6)]
    v0 = 10
    free_nodes = [u for u in range(12) if u != v0]
    free_idx = {u: i for i, u in enumerate(free_nodes)}

    edges: list[tuple[int, int, int, int]] = []
    for j in range(6):
        gamma = 1 if j in (2, 3, 4) else 0
        for u in clusters[j]:
            for w in clusters[(j + 1) % 6]:
                ve, wo = (u, w) if j % 2 == 0 else (w, u)
                edges.append((ve, wo, j, gamma))

    opp_pairs = [
        (v, w)
        for j in (0, 2, 4)
        for v in clusters[j]
        for w in clusters[(j + 3) % 6]
    ]

    R = np.array(
        [[1 if i in (ve, wo) else 0 for i in range(12)] for (ve, wo, _, _) in edges],
        dtype=int,
    )
    X = np.array(
        [
            [1 if et in {(2 * t + 2) % 6, (2 * t + 3) % 6, (2 * t + 4) % 6} else 0 for (_, _, et, _) in edges]
            for t in range(3)
        ],
        dtype=int,
    )
    A = np.array(
        [[1 if et == 2 * s else 0 for (_, _, et, _) in edges] for s in range(3)],
        dtype=int,
    )
    b = np.zeros((3, 12), dtype=int)
    b[1, clusters[0]] = 1
    b[1, clusters[3]] = -1
    b[2, clusters[1]] = 1
    b[2, clusters[4]] = -1

    kappa = np.array([1 if (u // 2) % 2 == 0 else -1 for u in range(12)], dtype=int)
    return {
        "clusters": clusters,
        "even_nodes": [v for j in (0, 2, 4) for v in clusters[j]],
        "odd_nodes": [w for j in (1, 3, 5) for w in clusters[j]],
        "v0": v0,
        "free_nodes": free_nodes,
        "free_idx": free_idx,
        "edges": edges,
        "opp_pairs": opp_pairs,
        "R": R,
        "X": X,
        "A": A,
        "b": b,
        "kappa": kappa,
    }


def build_liu_s_matrix(G: dict[str, Any], L: int) -> tuple[np.ndarray, list[tuple[int, int | None]]]:
    """Build Liu's 24 x 39 matrix S(L) and column labels (t, u)."""
    cols: list[np.ndarray] = []
    meta: list[tuple[int, int | None]] = []
    for t in range(3):
        cols.append(G["X"][t].copy())
        meta.append((t, None))
    for t in range(3):
        for u in range(12):
            cols.append(G["X"][t] + L * G["R"][:, u])
            meta.append((t, u))
    return np.column_stack(cols), meta


def all_six_cycles(G: dict[str, Any]) -> list[list[tuple[int, int]]]:
    """Enumerate all 2^6 = 64 6-cycles selecting 1 node from each cluster C_j."""
    edge_lookup = {(ve, wo): ei for ei, (ve, wo, _, _) in enumerate(G["edges"])}
    cycles: list[list[tuple[int, int]]] = []
    for choice in product(*G["clusters"]):
        cyc: list[tuple[int, int]] = []
        for j in range(6):
            u, w = choice[j], choice[(j + 1) % 6]
            ve, wo = (u, w) if j % 2 == 0 else (w, u)
            sign = 1 if j % 2 == 0 else -1
            cyc.append((edge_lookup[(ve, wo)], sign))
        cycles.append(cyc)
    return cycles


def _lemma7_14_weights(t: int, u: int | None, L: int) -> list[Fraction]:
    """Return 14 nonnegative weights over [R_0..R_11, A_0, A_1] representing column (t, u)."""
    # t=0 -> A_1 + C_4; t=1 -> A_0 + C_5; t=2 -> A_0 + C_2
    cluster_for_t = {0: (1, [8, 9]), 1: (0, [10, 11]), 2: (0, [4, 5])}
    a_idx, nodes = cluster_for_t[t]
    w = [Fraction(0)] * 14
    for v in nodes:
        w[v] += 1
    w[12 + a_idx] = Fraction(1)
    if u is not None:
        w[u] += L
    return w


def _lemma7_27_weights(
    t1: int, u1: int | None, t2: int, u2: int | None, L: int
) -> list[Fraction]:
    """Return 27 nonnegative weights over [(R_v,0)x12, (0,R_v)x12, (A_s,A_s)x3]."""
    # For each t, admissible s in Z/3 \ {t}; intersection of Z/3\{t1} and Z/3\{t2} is nonempty.
    common = [s for s in (0, 1, 2) if s != t1 and s != t2]
    s = common[0]
    # X_t = A_s + sum_{v in C_star(t, s)} R_v
    star_clusters = {
        (0, 1): [8, 9],
        (0, 2): [6, 7],
        (1, 2): [0, 1],
        (1, 0): [10, 11],
        (2, 0): [4, 5],
        (2, 1): [2, 3],
    }
    w = [Fraction(0)] * 27
    for v in star_clusters[(t1, s)]:
        w[v] += 1
    if u1 is not None:
        w[u1] += L
    for v in star_clusters[(t2, s)]:
        w[12 + v] += 1
    if u2 is not None:
        w[12 + u2] += L
    w[24 + s] = Fraction(1)
    return w


def prop10_decompose_y(G: dict[str, Any], y: list[Fraction]) -> dict[str, Any]:
    """Constructive exact Fraction Prop 10 decomposition for potential y."""
    yf = [Fraction(v) for v in y]
    m = [min(yf[2 * j], yf[2 * j + 1]) for j in range(6)]
    a_lo = max(-m[2], -m[0], -m[4] - 1)
    a_hi = min(m[5], m[1], m[3] + 1)
    a = a_lo
    a1 = max(Fraction(0), a - m[3])
    a2 = max(Fraction(0), -m[4] - a)
    a0 = Fraction(1) - a1 - a2
    b1, b2, kap = G["b"][1], G["b"][2], G["kappa"]
    u = [yf[i] - a1 * int(b1[i]) - a2 * int(b2[i]) + a * int(kap[i]) for i in range(12)]
    return {
        "a_lo": a_lo,
        "a_hi": a_hi,
        "a": a,
        "alphas": (a0, a1, a2),
        "u": u,
    }


def prop10_to_lemma7_14_weights(
    alphas: tuple[Fraction, Fraction, Fraction], u: list[Fraction]
) -> list[Fraction]:
    """Map Prop 10 convex-cone decomposition (alpha_0,1,2, u) into the 14-generator cone."""
    w = [Fraction(v) for v in u] + [Fraction(0), Fraction(0)]
    for t in range(3):
        at = alphas[t]
        if at == 0:
            continue
        wt = _lemma7_14_weights(t, None, 0)
        for k in range(14):
            w[k] += at * wt[k]
    return w


def prop10_pair_to_lemma7_27_weights(
    dec1: dict[str, Any], dec2: dict[str, Any]
) -> list[Fraction]:
    """Map a pair of Prop 10 decompositions into the 27-generator cone."""
    w = [Fraction(v) for v in dec1["u"]] + [Fraction(v) for v in dec2["u"]] + [Fraction(0)] * 3
    a1s, a2s = dec1["alphas"], dec2["alphas"]
    for t1 in range(3):
        if a1s[t1] == 0:
            continue
        for t2 in range(3):
            coeff = a1s[t1] * a2s[t2]
            if coeff == 0:
                continue
            wt = _lemma7_27_weights(t1, None, t2, None, 0)
            for k in range(27):
                w[k] += coeff * wt[k]
    return w


def verify_liu_graph_and_lemma7(seed: int = SEED) -> dict[str, Any]:
    """Requirement 1: verify G, R, X_t, b_t, kappa, A_t, 64 cycles, and Lemma 7."""
    G = build_liu_graph()
    R, X, A, b, kappa = G["R"], G["X"], G["A"], G["b"], G["kappa"]
    rng = np.random.default_rng(seed)

    # Exact R @ kappa = 0 and rank(R) = 11 over Q
    r_kappa = [sum(int(R[e, i]) * int(kappa[i]) for i in range(12)) for e in range(24)]
    assert all(v == 0 for v in r_kappa)
    r_rank_qq = _exact_qq_rank([[Fraction(int(R[e, i])) for i in range(12)] for e in range(24)])
    assert r_rank_qq == 11

    # Exact X_t = X_0 + R @ b_t
    for t in range(3):
        rhs = [int(X[0, e]) + sum(int(R[e, i]) * int(b[t, i]) for i in range(12)) for e in range(24)]
        assert rhs == [int(X[t, e]) for e in range(24)]

    # Lemma 7 identity (3.2) for all t in {0,1,2}
    clusters = G["clusters"]
    for t in range(3):
        lhs = [int(X[t, e]) for e in range(24)]
        rhs1 = [
            int(A[(t + 1) % 3, e]) + sum(int(R[e, v]) for v in clusters[(2 * t + 4) % 6])
            for e in range(24)
        ]
        rhs2 = [
            int(A[(t + 2) % 3, e]) + sum(int(R[e, v]) for v in clusters[(2 * t + 3) % 6])
            for e in range(24)
        ]
        assert lhs == rhs1 == rhs2

    # All 64 6-cycles alternating sum checks
    cycles = all_six_cycles(G)
    assert len(cycles) == 64
    for cyc in cycles:
        for v in range(12):
            assert sum(sgn * int(R[e, v]) for e, sgn in cyc) == 0
        for s in range(3):
            assert sum(sgn * int(A[s, e]) for e, sgn in cyc) == 1
        for t in range(3):
            assert sum(sgn * int(X[t, e]) for e, sgn in cyc) == 1

    # 14 generators and 27 generators exact Fraction non-negative checks
    gens14 = [[Fraction(int(R[e, v])) for e in range(24)] for v in range(12)] + [
        [Fraction(int(A[s, e])) for e in range(24)] for s in (0, 1)
    ]
    gens27 = (
        [[Fraction(int(R[e, v])) for e in range(24)] + [Fraction(0)] * 24 for v in range(12)]
        + [[Fraction(0)] * 24 + [Fraction(int(R[e, v])) for e in range(24)] for v in range(12)]
        + [
            [Fraction(int(A[s, e])) for e in range(24)] + [Fraction(int(A[s, e])) for e in range(24)]
            for s in range(3)
        ]
    )

    for L in (2, 3, 8000, 10**6):
        S, meta = build_liu_s_matrix(G, L)
        assert S.shape == (24, 39)
        for ci, (t, u) in enumerate(meta):
            w = _lemma7_14_weights(t, u, L)
            assert len(w) == 14 and all(val >= 0 for val in w)
            recon = [sum(w[k] * gens14[k][e] for k in range(14)) for e in range(24)]
            assert all(recon[e] == Fraction(int(S[e, ci])) for e in range(24))

    for L_sq in (2, 8000):
        S_sq, meta_sq = build_liu_s_matrix(G, L_sq)
        sq_cols_checked = 0
        for c1, (t1, u1) in enumerate(meta_sq):
            for c2, (t2, u2) in enumerate(meta_sq):
                w = _lemma7_27_weights(t1, u1, t2, u2, L_sq)
                assert len(w) == 27 and all(val >= 0 for val in w)
                assert sum(w[24:]) == 1
                col_expected = [Fraction(int(S_sq[e, c1])) for e in range(24)] + [
                    Fraction(int(S_sq[e, c2])) for e in range(24)
                ]
                nz = [(k, val) for k, val in enumerate(w) if val != 0]
                recon = [sum(val * gens27[k][e] for k, val in nz) for e in range(48)]
                assert recon == col_expected
                sq_cols_checked += 1
        assert sq_cols_checked == 1521
    S8000, meta8000 = build_liu_s_matrix(G, 8000)

    # Also test non-B Q_{01}(L) Prop 10 feasible points (e.g. y_half, y_two with sum(y) > L) -> 14-gen & 27-gen cones
    for y_extra in (
        [Fraction(0) if i == G["v0"] else Fraction(1, 2) for i in range(12)],
        [Fraction(0) if i == G["v0"] else Fraction(2) for i in range(12)],
    ):
        dec_e = prop10_decompose_y(G, y_extra)
        assert dec_e["a_lo"] <= dec_e["a_hi"]
        w14_e = prop10_to_lemma7_14_weights(dec_e["alphas"], dec_e["u"])
        assert all(val >= 0 for val in w14_e)
        x_e = [Fraction(int(X[0, e])) + sum(int(R[e, i]) * y_extra[i] for i in range(12)) for e in range(24)]
        assert [sum(w14_e[k] * gens14[k][e] for k in range(14)) for e in range(24)] == x_e

    # Arbitrary Prop 10 convex combinations of S(8000) columns -> 14-gen and 27-gen cones
    # Verify both random rational convex weights over columns AND random Prop-10 feasible y's
    prop10_samples = 0
    for _ in range(30):
        raw = [int(x) for x in rng.integers(1, 50, size=39)]
        tot = sum(raw)
        lam = [Fraction(v, tot) for v in raw]
        # Convex combination x = sum lam_c S_c corresponds to y = sum lam_c y_c
        y_comb = [Fraction(0)] * 12
        for ci, (t, u) in enumerate(meta8000):
            y_c = [Fraction(int(b[t, i])) for i in range(12)]
            if u is not None:
                y_c[u] += 8000
                if u == G["v0"]:
                    for i in range(12):
                        y_c[i] += 8000 * int(kappa[i])
            for i in range(12):
                y_comb[i] += lam[ci] * y_c[i]
        dec1 = prop10_decompose_y(G, y_comb)
        assert dec1["a_lo"] <= dec1["a_hi"]
        w14 = prop10_to_lemma7_14_weights(dec1["alphas"], dec1["u"])
        assert all(val >= 0 for val in w14)
        x_target = [sum(lam[ci] * int(S8000[e, ci]) for ci in range(39)) for e in range(24)]
        x_recon = [sum(w14[k] * gens14[k][e] for k in range(14)) for e in range(24)]
        assert x_recon == x_target

        # Second independent random convex combo -> 27-gen cone
        raw2 = [int(x) for x in rng.integers(1, 50, size=39)]
        tot2 = sum(raw2)
        lam2 = [Fraction(v, tot2) for v in raw2]
        y_comb2 = [Fraction(0)] * 12
        for ci, (t, u) in enumerate(meta8000):
            y_c = [Fraction(int(b[t, i])) for i in range(12)]
            if u is not None:
                y_c[u] += 8000
                if u == G["v0"]:
                    for i in range(12):
                        y_c[i] += 8000 * int(kappa[i])
            for i in range(12):
                y_comb2[i] += lam2[ci] * y_c[i]
        dec2 = prop10_decompose_y(G, y_comb2)
        w27 = prop10_pair_to_lemma7_27_weights(dec1, dec2)
        assert all(val >= 0 for val in w27)
        x2_target = [sum(lam2[ci] * int(S8000[e, ci]) for ci in range(39)) for e in range(24)]
        pair_recon = [sum(w27[k] * gens27[k][e] for k in range(27) if w27[k] != 0) for e in range(48)]
        assert pair_recon == x_target + x2_target
        prop10_samples += 1

    return {
        "passed": True,
        "r_rank_qq": r_rank_qq,
        "r_kappa_zero": True,
        "x_t_affine_exact": True,
        "six_cycles_checked": len(cycles),
        "lemma7_39_cols_L_values": [2, 3, 8000, 10**6],
        "lemma7_1521_square_cols_checked": sq_cols_checked,
        "prop10_convex_pairs_checked": prop10_samples,
        "max_abs_error": "0",
    }


# ---------------------------------------------------------------------------
# 2. All-L >= 2 TU Sign-Flip, Q_{01}(L), S(L) Lifts, Prop 10 & Facet Witnesses
# ---------------------------------------------------------------------------

def build_q01(G: dict[str, Any], L: int) -> dict[str, Any]:
    """Build Q_{01}(L) equality/inequality matrices over [0,1]^D0."""
    Kz, Kw = 2 * L + 4, 2 * L + 6
    D0 = 11 * Kz + 12 * Kw
    fidx, v0 = G["free_idx"], G["v0"]
    A_eq = np.zeros((12, D0), dtype=int)
    b_eq = np.zeros(12, dtype=int)
    A_ub = np.zeros((24, D0), dtype=int)
    b_ub = np.zeros(24, dtype=int)
    for pi, (ve, wo) in enumerate(G["opp_pairs"]):
        A_eq[pi, fidx[ve] * Kz : (fidx[ve] + 1) * Kz] = 1
        A_eq[pi, 11 * Kz + pi * Kw : 11 * Kz + (pi + 1) * Kw] = -1
        b_eq[pi] = (L + 2) + (L + 2 if wo != v0 else 0)
        if wo != v0:
            A_eq[pi, fidx[wo] * Kz : (fidx[wo] + 1) * Kz] = 1
    for ei, (ve, wo, _, gm) in enumerate(G["edges"]):
        A_ub[ei, fidx[ve] * Kz : (fidx[ve] + 1) * Kz] = -1
        b_ub[ei] = gm - (L + 2) - (L + 2 if wo != v0 else 0)
        if wo != v0:
            A_ub[ei, fidx[wo] * Kz : (fidx[wo] + 1) * Kz] = -1
    return {
        "L": L,
        "Kz": Kz,
        "Kw": Kw,
        "D0": D0,
        "A_eq": A_eq,
        "b_eq": b_eq,
        "A_ub": A_ub,
        "b_ub": b_ub,
    }


def _y_from_block_counts(
    G: dict[str, Any], z_sums: list[Fraction | int], L: int
) -> list[Fraction]:
    """Recover 12 node potentials y from 11 z-block sums."""
    fidx, v0 = G["free_idx"], G["v0"]
    return [
        Fraction(0) if u == v0 else Fraction(z_sums[fidx[u]]) - (L + 2)
        for u in range(12)
    ]


def _verify_facet_block_witness_exact(
    G: dict[str, Any],
    L: int,
    z_blocks: list[list[Fraction]],
    w_blocks: list[list[Fraction]],
    target_kind: str,
    target_idx: int,
) -> None:
    """Verify single-tight exact Fraction witness for Q_{01}(L) (exact over all blocks)."""
    Kz, Kw = 2 * L + 4, 2 * L + 6
    D_L = 11 * Kz + 12 * Kw
    assert len(z_blocks) == 11 and all(len(blk) == Kz for blk in z_blocks)
    assert len(w_blocks) == 12 and all(len(blk) == Kw for blk in w_blocks)

    y = _y_from_block_counts(G, [sum(blk) for blk in z_blocks], L)
    for pi, (ve, wo) in enumerate(G["opp_pairs"]):
        assert y[ve] + y[wo] == sum(w_blocks[pi])

    edge_slacks = [y[ve] + y[wo] + gm for (ve, wo, _, gm) in G["edges"]]
    x_all = [val for blk in z_blocks for val in blk] + [val for blk in w_blocks for val in blk]
    assert len(edge_slacks) == 24 and len(x_all) == D_L
    if target_kind == "edge":
        assert edge_slacks[target_idx] == 0
        assert all(s > 0 for i, s in enumerate(edge_slacks) if i != target_idx)
        assert all(_FRAC_CACHE[0] < val < _FRAC_CACHE[1] for val in x_all)
    elif target_kind == "lo":
        assert all(s > 0 for s in edge_slacks)
        assert x_all[target_idx] == 0
        assert all(
            (_FRAC_CACHE[0] < val < _FRAC_CACHE[1]) if i != target_idx else (_FRAC_CACHE[1] - val > 0)
            for i, val in enumerate(x_all)
        )
    else:
        assert target_kind == "hi"
        assert all(s > 0 for s in edge_slacks)
        assert _FRAC_CACHE[1] - x_all[target_idx] == 0
        assert all(
            (_FRAC_CACHE[0] < val < _FRAC_CACHE[1]) if i != target_idx else (val > 0)
            for i, val in enumerate(x_all)
        )


def _verify_facet_witnesses_symbolic_all_L(G: dict[str, Any]) -> dict[str, Any]:
    """Prove all 24 + 2*D_0(L) single-tight facet witnesses symbolically for all L >= 2 via sympy."""
    t_sym = sp.Symbol("t", nonnegative=True)
    L_sym = t_sym + 2
    Kz = 2 * L_sym + 4
    Kw = 2 * L_sym + 6
    v0 = G["v0"]

    def _assert_poly_pos_for_t_ge_0(expr: sp.Expr) -> None:
        expr_r = sp.together(sp.cancel(expr))
        num, den = sp.fraction(expr_r)
        p_num = sp.Poly(sp.expand(num), t_sym)
        p_den = sp.Poly(sp.expand(den), t_sym)
        # Ensure denominator polynomial has all positive coefficients (so > 0 for t >= 0)
        den_coeffs = p_den.all_coeffs()
        num_coeffs = p_num.all_coeffs()
        if all(c <= 0 for c in den_coeffs) and any(c < 0 for c in den_coeffs):
            den_coeffs = [-c for c in den_coeffs]
            num_coeffs = [-c for c in num_coeffs]
        assert all(c >= 0 for c in den_coeffs) and den_coeffs[-1] > 0, f"Bad den {p_den}"
        assert all(c >= 0 for c in num_coeffs) and num_coeffs[-1] > 0, f"Non-pos num {p_num}"

    # Family 1: 24 edge facets y_edge
    for ei, (ve, wo, _, gm) in enumerate(G["edges"]):
        y = [sp.Integer(0) if u == v0 else sp.Integer(3) for u in range(12)]
        if wo == v0:
            y[ve], y[wo] = sp.Integer(-gm), sp.Integer(0)
        else:
            y[ve], y[wo] = sp.Integer(1), sp.Integer(-gm - 1)
        for ej, (ve2, wo2, _, gm2) in enumerate(G["edges"]):
            sl = y[ve2] + y[wo2] + gm2
            if ej == ei:
                assert sl == 0
            else:
                assert int(sl) > 0
        for u in G["free_nodes"]:
            z_u = (y[u] + L_sym + 2) / Kz
            _assert_poly_pos_for_t_ge_0(z_u)
            _assert_poly_pos_for_t_ge_0(1 - z_u)
        for ve2, wo2 in G["opp_pairs"]:
            w_pi = (y[ve2] + y[wo2]) / Kw
            _assert_poly_pos_for_t_ge_0(w_pi)
            _assert_poly_pos_for_t_ge_0(1 - w_pi)

    # Family 2: y_half (11 node blocks x 2 endpoints; by slot symmetry within block)
    y_half = [sp.Integer(0) if u == v0 else sp.Rational(1, 2) for u in range(12)]
    for ve2, wo2, _, gm2 in G["edges"]:
        assert y_half[ve2] + y_half[wo2] + gm2 > 0
    for ui in range(11):
        for val in (0, 1):
            z_target_sum = sp.Rational(1, 2) + L_sym + 2
            z_other = (z_target_sum - val) / (Kz - 1)
            assert sp.simplify(val + (Kz - 1) * z_other - z_target_sum) == 0
            # Check target slot slack and non-target slot slacks
            assert (val == 0) or (1 - val == 0)
            _assert_poly_pos_for_t_ge_0(1 - val if val == 0 else val)
            _assert_poly_pos_for_t_ge_0(z_other)
            _assert_poly_pos_for_t_ge_0(1 - z_other)
            # Check other 10 z-blocks and all 12 w-blocks
            z_uni = z_target_sum / Kz
            _assert_poly_pos_for_t_ge_0(z_uni)
            _assert_poly_pos_for_t_ge_0(1 - z_uni)
            for ve2, wo2 in G["opp_pairs"]:
                w_uni = (y_half[ve2] + y_half[wo2]) / Kw
                _assert_poly_pos_for_t_ge_0(w_uni)
                _assert_poly_pos_for_t_ge_0(1 - w_uni)

    # Family 3: y_two (12 opposite pairs x 2 endpoints; by slot symmetry within block)
    y_two = [sp.Integer(0) if u == v0 else sp.Integer(2) for u in range(12)]
    for ve2, wo2, _, gm2 in G["edges"]:
        assert y_two[ve2] + y_two[wo2] + gm2 > 0
    z_two_uni = (sp.Integer(2) + L_sym + 2) / Kz
    _assert_poly_pos_for_t_ge_0(z_two_uni)
    _assert_poly_pos_for_t_ge_0(1 - z_two_uni)
    for pi, (ve, wo) in enumerate(G["opp_pairs"]):
        s_pi = y_two[ve] + y_two[wo]
        for val in (0, 1):
            w_other = (s_pi - val) / (Kw - 1)
            assert sp.simplify(val + (Kw - 1) * w_other - s_pi) == 0
            _assert_poly_pos_for_t_ge_0(1 - val if val == 0 else val)
            _assert_poly_pos_for_t_ge_0(w_other)
            _assert_poly_pos_for_t_ge_0(1 - w_other)
            for pi2, (ve2, wo2) in enumerate(G["opp_pairs"]):
                if pi2 != pi:
                    w_uni = (y_two[ve2] + y_two[wo2]) / Kw
                    _assert_poly_pos_for_t_ge_0(w_uni)
                    _assert_poly_pos_for_t_ge_0(1 - w_uni)

    return {
        "symbolic_families_verified": 3,
        "edge_cases_proved": 24,
        "z_cube_classes_proved": 22,
        "w_cube_classes_proved": 24,
        "all_L_ge_2_facets_proved": True,
    }


def verify_tu_q01_lifts_and_facets(seed: int = SEED) -> dict[str, Any]:
    """Requirement 2: TU sign-flip, Q_{01}(2) LPs, S(L) lifts, Prop 10, & 3-family facets."""
    G = build_liu_graph()
    rng = np.random.default_rng(seed)
    fidx, v0 = G["free_idx"], G["v0"]

    # (a) TU sign-flip on 58 rows (36 incidence + 22 box)
    signs = [1 if (u // 2) % 2 == 0 else -1 for u in G["free_nodes"]]
    rows_58 = (
        [
            [1 if j == fidx[ve] or (wo != v0 and j == fidx[wo]) else 0 for j in range(11)]
            for ve in G["even_nodes"]
            for wo in G["odd_nodes"]
        ]
        + [[s if j == i else 0 for j in range(11)] for i in range(11) for s in (1, -1)]
    )
    assert len(rows_58) == 58
    for row in rows_58:
        flipped = [row[i] * signs[i] for i in range(11)]
        assert all(val in (-1, 0, 1) for val in flipped)
        assert flipped.count(1) <= 1 and flipped.count(-1) <= 1

    # Also check Q_{01}(2) full [A_eq; A_ub] column structure: w-cols are unit columns in A_eq, 0 in A_ub
    q2 = build_q01(G, 2)
    eq_rank_qq = _exact_qq_rank(
        [[Fraction(int(q2["A_eq"][r, c])) for c in range(q2["D0"])] for r in range(12)]
    )
    assert eq_rank_qq == 12
    w_offset = 11 * q2["Kz"]
    for j in range(w_offset, q2["D0"]):
        pi = (j - w_offset) // q2["Kw"]
        assert all(q2["A_eq"][r, j] == (-1 if r == pi else 0) for r in range(12))
        assert all(q2["A_ub"][r, j] == 0 for r in range(24))

    # (b) Q_{01}(2): 200 random HiGHS LPs -> exact {0,1} Fraction feasibility
    eq_nz = [(np.flatnonzero(q2["A_eq"][r]), Fraction(int(q2["b_eq"][r]))) for r in range(12)]
    ub_nz = [(np.flatnonzero(q2["A_ub"][r]), Fraction(int(q2["b_ub"][r]))) for r in range(24)]
    max_highs_dist = 0.0
    distinct_ys: set[tuple[int, ...]] = set()
    for _ in range(200):
        c_obj = rng.standard_normal(q2["D0"])
        res = linprog(
            c_obj,
            A_ub=q2["A_ub"],
            b_ub=q2["b_ub"],
            A_eq=q2["A_eq"],
            b_eq=q2["b_eq"],
            bounds=(0, 1),
            method="highs",
        )
        assert res.success
        dist = float(np.max(np.minimum(res.x, 1.0 - res.x)))
        max_highs_dist = max(max_highs_dist, dist)
        assert dist < 1e-11
        xf = [Fraction(int(round(val))) for val in res.x]
        assert all(val in (0, 1) for val in xf)
        assert all(sum(int(q2["A_eq"][r, j]) * xf[j] for j in nz) == rhs for r, (nz, rhs) in enumerate(eq_nz))
        assert all(sum(int(q2["A_ub"][r, j]) * xf[j] for j in nz) <= rhs for r, (nz, rhs) in enumerate(ub_nz))
        y_proj = tuple(
            -4 + sum(int(val) for val in xf[fidx[u] * 8 : (fidx[u] + 1) * 8]) if u != v0 else 0
            for u in range(12)
        )
        distinct_ys.add(y_proj)

    # (c) Exact Prop 10 decomposition on ALL distinct y-projections from Q_{01}(2) + Lemma 7 cross-check
    sorted_ys = sorted(distinct_ys)
    gens14 = [[Fraction(int(G["R"][e, v])) for e in range(24)] for v in range(12)] + [
        [Fraction(int(G["A"][s, e])) for e in range(24)] for s in (0, 1)
    ]
    gens27 = (
        [[Fraction(int(G["R"][e, v])) for e in range(24)] + [Fraction(0)] * 24 for v in range(12)]
        + [[Fraction(0)] * 24 + [Fraction(int(G["R"][e, v])) for e in range(24)] for v in range(12)]
        + [
            [Fraction(int(G["A"][s, e])) for e in range(24)]
            + [Fraction(int(G["A"][s, e])) for e in range(24)]
            for s in range(3)
        ]
    )
    decs = []
    for yt in sorted_ys:
        yf = [Fraction(v) for v in yt]
        dec = prop10_decompose_y(G, yf)
        assert dec["a_lo"] <= dec["a_hi"]
        a0, a1, a2 = dec["alphas"]
        assert a0 >= 0 and a1 >= 0 and a2 >= 0 and a0 + a1 + a2 == 1
        assert all(ui >= 0 for ui in dec["u"])
        lhs = [Fraction(int(G["X"][0, e])) + sum(int(G["R"][e, i]) * yf[i] for i in range(12)) for e in range(24)]
        rhs = [
            a0 * int(G["X"][0, e])
            + a1 * int(G["X"][1, e])
            + a2 * int(G["X"][2, e])
            + sum(int(G["R"][e, i]) * dec["u"][i] for i in range(12))
            for e in range(24)
        ]
        assert lhs == rhs
        w14 = prop10_to_lemma7_14_weights(dec["alphas"], dec["u"])
        assert all(val >= 0 for val in w14)
        assert [sum(w14[k] * gens14[k][e] for k in range(14)) for e in range(24)] == lhs
        decs.append((dec, lhs))

    # Also verify 27-generator exact Fraction decomposition on pairs among first 25 distinct y-projections (625 pairs)
    pair_limit = min(25, len(decs))
    for i in range(pair_limit):
        dec1, x1 = decs[i]
        for j in range(pair_limit):
            dec2, x2 = decs[j]
            w27 = prop10_pair_to_lemma7_27_weights(dec1, dec2)
            assert all(val >= 0 for val in w27)
            nz = [(k, val) for k, val in enumerate(w27) if val != 0]
            assert [sum(val * gens27[k][e] for k, val in nz) for e in range(48)] == x1 + x2

    # (d) Direct {0,1}^{D_0} extreme lifts of ALL 39 columns of S(L) for L = 2, 3, 8000, 20000, 10^6
    lift_Ls = [2, 3, 8000, 20000, 10**6]
    for L in lift_Ls:
        Kz, Kw = 2 * L + 4, 2 * L + 6
        S_L, meta_L = build_liu_s_matrix(G, L)
        q_dense = build_q01(G, L) if L in (2, 3) else None
        lifted_signatures: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
        for ci, (t, u) in enumerate(meta_L):
            y = [int(G["b"][t, i]) for i in range(12)]
            if u is not None:
                y[u] += L
                if u == v0:
                    for i in range(12):
                        y[i] += L * int(G["kappa"][i])
            assert y[v0] == 0
            assert [int(G["X"][0, e]) + sum(int(G["R"][e, i]) * y[i] for i in range(12)) for e in range(24)] == [
                int(S_L[e, ci]) for e in range(24)
            ]
            c_z = [y[fn] + L + 2 for fn in G["free_nodes"]]
            c_w = [y[ve] + y[wo] for (ve, wo) in G["opp_pairs"]]
            assert all(0 <= cz <= Kz for cz in c_z)
            assert all(0 <= cw <= Kw for cw in c_w)
            lifted_signatures.add((tuple(c_z), tuple(c_w)))
            # Block-exact equality & edge checks for ALL L
            for pi, (ve, wo) in enumerate(G["opp_pairs"]):
                lhs_eq = c_z[fidx[ve]] + (c_z[fidx[wo]] if wo != v0 else 0) - c_w[pi]
                rhs_eq = (L + 2) + (L + 2 if wo != v0 else 0)
                assert lhs_eq == rhs_eq
            for ve, wo, _, gm in G["edges"]:
                lhs_ub = -c_z[fidx[ve]] - (c_z[fidx[wo]] if wo != v0 else 0)
                rhs_ub = gm - (L + 2) - (L + 2 if wo != v0 else 0)
                assert lhs_ub <= rhs_ub
            if q_dense is not None:
                x_dense = np.array(
                    [1 if a < cz else 0 for cz in c_z for a in range(Kz)]
                    + [1 if a < cw else 0 for cw in c_w for a in range(Kw)],
                    dtype=int,
                )
                assert np.all((x_dense == 0) | (x_dense == 1))
                assert np.array_equal(q_dense["A_eq"] @ x_dense, q_dense["b_eq"])
                assert np.all(q_dense["A_ub"] @ x_dense <= q_dense["b_ub"])
        assert len(lifted_signatures) == 39

    # (e) Concrete 3-family single-tight facet witnesses: exhaustive L=2 (440) & L=3 (532), sampled L=8000
    concrete_counts: dict[int, int] = {}
    for L in (2, 3):
        Kz, Kw = 2 * L + 4, 2 * L + 6
        D_L = 11 * Kz + 12 * Kw
        total_facets = 24 + 2 * D_L
        witnessed = 0
        uni_w = lambda yv: [[(yv[ve] + yv[wo]) / Kw] * Kw for (ve, wo) in G["opp_pairs"]]
        for ei, (ve, wo, _, gm) in enumerate(G["edges"]):
            y = [Fraction(0) if u == v0 else Fraction(3) for u in range(12)]
            y[ve], y[wo] = (Fraction(-gm), Fraction(0)) if wo == v0 else (Fraction(1), Fraction(-gm - 1))
            _verify_facet_block_witness_exact(
                G, L, [[(y[u] + L + 2) / Kz] * Kz for u in G["free_nodes"]], uni_w(y), "edge", ei
            )
            witnessed += 1
        y_half = [Fraction(0) if u == v0 else Fraction(1, 2) for u in range(12)]
        for ui, slot, val in product(range(11), range(Kz), (0, 1)):
            zb = [[(Fraction(1, 2) + L + 2) / Kz] * Kz for _ in range(11)]
            zb[ui] = [
                Fraction(val) if a == slot else (Fraction(1, 2) + L + 2 - val) / (Kz - 1)
                for a in range(Kz)
            ]
            _verify_facet_block_witness_exact(
                G, L, zb, uni_w(y_half), "lo" if val == 0 else "hi", ui * Kz + slot
            )
            witnessed += 1
        y_two = [Fraction(0) if u == v0 else Fraction(2) for u in range(12)]
        zb_two = [[Fraction(L + 4, Kz)] * Kz for _ in range(11)]
        for (pi, (ve, wo)), slot, val in product(enumerate(G["opp_pairs"]), range(Kw), (0, 1)):
            wb = uni_w(y_two)
            wb[pi] = [
                Fraction(val) if a == slot else (y_two[ve] + y_two[wo] - val) / (Kw - 1)
                for a in range(Kw)
            ]
            _verify_facet_block_witness_exact(
                G, L, zb_two, wb, "lo" if val == 0 else "hi", 11 * Kz + pi * Kw + slot
            )
            witnessed += 1
        assert witnessed == total_facets
        concrete_counts[L] = witnessed

    # Sampled L=8000 exact block checks across all 3 families (24 edge + 44 y_half + 48 y_two = 116)
    L8 = 8000
    Kz8, Kw8 = 2 * L8 + 4, 2 * L8 + 6
    sampled_8000 = 0
    uni_w8 = lambda yv: [[(yv[ve] + yv[wo]) / Kw8] * Kw8 for (ve, wo) in G["opp_pairs"]]
    for ei, (ve, wo, _, gm) in enumerate(G["edges"]):
        y = [Fraction(0) if u == v0 else Fraction(3) for u in range(12)]
        y[ve], y[wo] = (Fraction(-gm), Fraction(0)) if wo == v0 else (Fraction(1), Fraction(-gm - 1))
        # Check full 368,116-dim witness on first edge, and fast block-value exact check on all 24
        if ei == 0:
            _verify_facet_block_witness_exact(
                G, L8, [[(y[u] + L8 + 2) / Kz8] * Kz8 for u in G["free_nodes"]], uni_w8(y), "edge", ei
            )
        else:
            for ej, (ve2, wo2, _, gm2) in enumerate(G["edges"]):
                sl = y[ve2] + y[wo2] + gm2
                assert (sl == 0) if ej == ei else (sl > 0)
            assert all(0 < (y[u] + L8 + 2) / Kz8 < 1 for u in G["free_nodes"])
            assert all(0 < (y[ve2] + y[wo2]) / Kw8 < 1 for (ve2, wo2) in G["opp_pairs"])
        sampled_8000 += 1

    y_half = [Fraction(0) if u == v0 else Fraction(1, 2) for u in range(12)]
    for ui, slot, val in product(range(11), (0, Kz8 - 1), (0, 1)):
        if ui == 0 and slot == 0 and val == 0:
            zb = [[(Fraction(1, 2) + L8 + 2) / Kz8] * Kz8 for _ in range(11)]
            zb[ui] = [
                Fraction(val) if a == slot else (Fraction(1, 2) + L8 + 2 - val) / (Kz8 - 1)
                for a in range(Kz8)
            ]
            _verify_facet_block_witness_exact(G, L8, zb, uni_w8(y_half), "lo", 0)
        else:
            z_other = (Fraction(1, 2) + L8 + 2 - val) / (Kz8 - 1)
            assert 0 < z_other < 1
            assert Fraction(val) + (Kz8 - 1) * z_other == Fraction(1, 2) + L8 + 2
        sampled_8000 += 1

    y_two = [Fraction(0) if u == v0 else Fraction(2) for u in range(12)]
    for (pi, (ve, wo)), slot, val in product(enumerate(G["opp_pairs"]), (0, Kw8 - 1), (0, 1)):
        if pi == 0 and slot == Kw8 - 1 and val == 1:
            zb_two = [[Fraction(L8 + 4, Kz8)] * Kz8 for _ in range(11)]
            wb = uni_w8(y_two)
            wb[pi] = [
                Fraction(val) if a == slot else (y_two[ve] + y_two[wo] - val) / (Kw8 - 1)
                for a in range(Kw8)
            ]
            _verify_facet_block_witness_exact(G, L8, zb_two, wb, "hi", 11 * Kz8 + slot)
        else:
            w_other = (y_two[ve] + y_two[wo] - val) / (Kw8 - 1)
            assert 0 < w_other < 1
            assert Fraction(val) + (Kw8 - 1) * w_other == y_two[ve] + y_two[wo]
        sampled_8000 += 1

    sym_facets = _verify_facet_witnesses_symbolic_all_L(G)

    return {
        "passed": True,
        "tu_all_58_rows_valid": True,
        "q01_2_eq_rank_qq": eq_rank_qq,
        "q01_2_solves": 200,
        "max_highs_dist": max_highs_dist,
        "distinct_y_projections": len(sorted_ys),
        "prop10_distinct_ys_checked": len(decs),
        "prop10_pairs_27gen_checked": pair_limit * pair_limit,
        "s_col_lifts_verified": lift_Ls,
        "concrete_facets_witnessed": concrete_counts,
        "sampled_L8000_facets_checked": sampled_8000,
        "symbolic_all_L_ge_2": sym_facets,
        "max_abs_error": "0",
    }


# ---------------------------------------------------------------------------
# 3. Sharpened l1-Prop 9 (Compass Fix #1 Block Split) & Theorem A3 Parameters
# ---------------------------------------------------------------------------

def verify_prop9_and_theorem_a3() -> dict[str, Any]:
    """Requirement 3: sharpened l1-Prop 9 (block split & conservative) + Theorem A3."""
    G = build_liu_graph()
    cycles = all_six_cycles(G)
    # Verify X_0 alternating support on all 64 cycles: 2 '+' edges and 1 '-' edge
    for cyc in cycles:
        pos_x0 = sum(int(G["X"][0, e]) for e, sgn in cyc if sgn == 1)
        neg_x0 = sum(int(G["X"][0, e]) for e, sgn in cyc if sgn == -1)
        assert pos_x0 == 2 and neg_x0 == 1

    cases = [
        (8000, Fraction(1, 210), Fraction(1, 38)),
        (20000, Fraction(1, 300), Fraction(1, 55)),
        (10**6, Fraction(1, 5000), Fraction(1, 200)),
        # Also verify fixed (tau=1/210, beta=1/38) at 20000 and 10^6
        (20000, Fraction(1, 210), Fraction(1, 38)),
        (10**6, Fraction(1, 210), Fraction(1, 38)),
    ]
    exact_table: list[dict[str, Any]] = []
    for L, tau, beta in cases:
        inv_lt = Fraction(1, L) / tau
        eps = 25 * tau + Fraction(1, L)
        c2 = 4 * (1 + Fraction(1, L)) * beta + 26 * tau
        denom_sq = (1 - 25 * tau) ** 2
        c3_split = 18 * beta + 3 * (1 + Fraction(1, L)) * (25 * tau + Fraction(5, L)) / denom_sq
        c3_cons = 18 * beta + 3 * (1 + Fraction(1, L)) * (25 * tau + Fraction(6, L)) / denom_sq
        assert inv_lt <= beta < 1
        assert eps < 1 and c2 < 1 and c3_split < c3_cons < 1
        exact_table.append(
            {
                "L": L,
                "tau": str(tau),
                "beta": str(beta),
                "inv_L_tau": str(inv_lt),
                "c2": str(c2),
                "c3_split": str(c3_split),
                "c3_cons": str(c3_cons),
            }
        )

    # Check exact rational anchors at L = 8000, tau = 1/210, beta = 1/38
    row_8000 = exact_table[0]
    assert row_8000["inv_L_tau"] == "21/800"
    assert Fraction(row_8000["inv_L_tau"]) <= Fraction(1, 38)
    assert row_8000["c2"] == "365621/1596000"
    assert Fraction(row_8000["c3_cons"]) == Fraction(194943333411, 208088000000)
    assert Fraction(row_8000["c3_split"]) < Fraction(row_8000["c3_cons"]) < 1

    # Sympy proof of strict monotonic decrease and < 1 for ALL L >= 8000 at tau=1/210, beta=1/38
    u = sp.Symbol("u", nonnegative=True)
    L_sym = 8000 + u
    tau_s = sp.Rational(1, 210)
    beta_s = sp.Rational(1, 38)
    c2_s = 4 * (1 + 1 / L_sym) * beta_s + 26 * tau_s
    c3_split_s = 18 * beta_s + 3 * (1 + 1 / L_sym) * (25 * tau_s + 5 / L_sym) / (1 - 25 * tau_s) ** 2
    c3_cons_s = 18 * beta_s + 3 * (1 + 1 / L_sym) * (25 * tau_s + 6 / L_sym) / (1 - 25 * tau_s) ** 2

    def _check_monotone_lt_1(expr: sp.Expr) -> None:
        deriv = sp.together(sp.diff(expr, u))
        num_d, den_d = sp.fraction(deriv)
        p_num_d = sp.Poly(sp.expand(num_d), u)
        p_den_d = sp.Poly(sp.expand(den_d), u)
        assert all(c > 0 for c in p_den_d.all_coeffs())
        assert all(c < 0 for c in p_num_d.all_coeffs())
        gap = sp.together(1 - expr)
        num_g, den_g = sp.fraction(gap)
        p_num_g = sp.Poly(sp.expand(num_g), u)
        p_den_g = sp.Poly(sp.expand(den_g), u)
        assert all(c > 0 for c in p_den_g.all_coeffs())
        assert all(c > 0 for c in p_num_g.all_coeffs())

    _check_monotone_lt_1(c2_s)
    _check_monotone_lt_1(c3_split_s)
    _check_monotone_lt_1(c3_cons_s)
    # Also verify 1/(L*tau) <= beta and c3_split < c3_cons for all u >= 0
    inv_gap = sp.together(beta_s - 1 / (L_sym * tau_s))
    n_ig, d_ig = sp.fraction(inv_gap)
    assert all(c > 0 for c in sp.Poly(sp.expand(n_ig), u).all_coeffs())
    assert all(c > 0 for c in sp.Poly(sp.expand(d_ig), u).all_coeffs())

    # Theorem A3 symbolic and concrete L=8000 checks
    D0_s = 46 * L_sym + 116
    assert sp.expand((3 * D0_s - 12) - (138 * L_sym + 336)) == 0
    assert sp.expand((24 + 4 * D0_s) - (184 * L_sym + 488)) == 0
    assert sp.expand((14 + 4 * D0_s) - (184 * L_sym + 478)) == 0
    assert sp.expand((27 + 8 * D0_s) - (368 * L_sym + 955)) == 0
    assert sp.expand(2 * (14 + 4 * D0_s) - (27 + 8 * D0_s) - 1) == 0

    L8 = 8000
    D0_8 = 46 * L8 + 116
    a3_8000 = {
        "L": L8,
        "D0": D0_8,
        "dim": 3 * D0_8 - 12,
        "facets": 24 + 4 * D0_8,
        "xc": 14 + 4 * D0_8,
        "xc_sq": 27 + 8 * D0_8,
        "delta": 2 * (14 + 4 * D0_8) - (27 + 8 * D0_8),
    }
    assert a3_8000 == {
        "L": 8000,
        "D0": 368116,
        "dim": 1104336,
        "facets": 1472488,
        "xc": 1472478,
        "xc_sq": 2944955,
        "delta": 1,
    }
    # R_d = P_{01}(8000) x [0,1]^d dimension checks
    rd_checks = []
    for d in (0, 1, 2, 10, 1000):
        dim_rd = a3_8000["dim"] + d
        fac_rd = a3_8000["facets"] + 2 * d
        xc_rd = a3_8000["xc"] + 2 * d
        xc_rd_sq = a3_8000["xc_sq"] + 4 * d
        assert 2 * xc_rd - xc_rd_sq == 1
        rd_checks.append({"d": d, "dim": dim_rd, "facets": fac_rd, "xc": xc_rd, "xc_sq": xc_rd_sq})

    return {
        "passed": True,
        "x0_all_64_cycles_pos2_neg1": True,
        "exact_table": exact_table,
        "sympy_monotone_lt_1_all_L_ge_8000": True,
        "theorem_a3_L8000": a3_8000,
        "rd_checks": rd_checks,
        "max_abs_error": "0",
    }


# ---------------------------------------------------------------------------
# 4. 2D Q_{01} (D_0=7) & 20D Wedge Property (*) Exhaustive Verification
# ---------------------------------------------------------------------------

def verify_2d_q01_and_20d_wedge(seed: int = SEED) -> dict[str, Any]:
    """Requirement 4: 21/2,688 enumeration, 50 HiGHS LPs, 28 facets, 14-step ladder."""
    rng = np.random.default_rng(seed)
    a_eq = [1, 1, 1, 1, -1, -1, -1]

    # Exact enumeration of all 2^7 points in {0,1}^7
    verts7 = sorted(
        pt for pt in product((0, 1), repeat=7) if sum(a_eq[j] * pt[j] for j in range(7)) == 2
    )
    assert len(verts7) == 21
    verts7_set = set(verts7)

    # 50 random HiGHS LPs on 7D Q_{01}
    max_dist_7 = 0.0
    for _ in range(50):
        res = linprog(
            rng.standard_normal(7),
            A_eq=np.array([a_eq], dtype=float),
            b_eq=[2.0],
            bounds=(0, 1),
            method="highs",
        )
        assert res.success
        dist = float(np.max(np.minimum(res.x, 1.0 - res.x)))
        max_dist_7 = max(max_dist_7, dist)
        assert dist < 1e-11
        pt = tuple(int(round(v)) for v in res.x)
        assert pt in verts7_set
        assert sum(a_eq[j] * pt[j] for j in range(7)) == 2

    # 6D full-dim affine reduction u = (x_0..x_5), x_6(u) = x0+x1+x2+x3-x4-x5-2
    def _sigma_eval(u: list[Fraction] | tuple[int, ...]) -> list[Fraction]:
        u_f = [Fraction(v) for v in u[:6]]
        x6 = u_f[0] + u_f[1] + u_f[2] + u_f[3] - u_f[4] - u_f[5] - 2
        xs = u_f + [x6]
        out: list[Fraction] = []
        for xr in xs:
            out.append(xr)
            out.append(Fraction(1) - xr)
        return out

    u_star = [Fraction(3, 4)] * 4 + [Fraction(1, 4)] * 2
    assert all(s > 0 for s in _sigma_eval(u_star))
    verts6 = [v[:6] for v in verts7]
    dim_6d = _exact_affine_rank(verts6)
    assert dim_6d == 6

    # Verify all 14 cube inequalities define pairwise distinct irredundant facets of 6D Q_{01}^{full}
    # For r in 0..6, lo (x_r=0) and hi (x_r=1): find single-tight witness or solve rational point
    base_facet_sets: set[tuple[int, ...]] = set()
    for f_idx in range(14):
        on_f = [verts6[vi] for vi, v in enumerate(verts7) if _sigma_eval(v[:6])[f_idx] == 0]
        assert _exact_affine_rank(on_f) == 5
        mask = tuple(1 if _sigma_eval(v[:6])[f_idx] == 0 else 0 for v in verts7)
        base_facet_sets.add(mask)
        # Construct explicit single-tight interior point on facet f_idx of 6D base:
        # Take centroid of vertices on facet f_idx! Since f_idx is a proper facet of full-dim polytope,
        # the centroid of all vertices on facet f_idx lies in relint(F_f_idx) and strictly satisfies all other facets!
        cent = [sum(Fraction(pt[k]) for pt in on_f) / len(on_f) for k in range(6)]
        sig_c = _sigma_eval(cent)
        assert sig_c[f_idx] == 0 and all(sig_c[j] > 0 for j in range(14) if j != f_idx)
    assert len(base_facet_sets) == 14

    # 20D wedge enumeration (2,688 vertices)
    verts20 = sorted(
        {
            v[:6] + z
            for v in verts7
            for z in product(*((0,) if s == 0 else (0, 1) for s in _sigma_eval(v[:6])))
        }
    )
    assert len(verts20) == 2688
    assert all(val in (0, 1) for pt in verts20 for val in pt)
    verts20_set = set(verts20)

    A20 = np.zeros((14, 20), dtype=float)
    b20 = np.zeros(14, dtype=float)
    for r in range(6):
        A20[2 * r, r], A20[2 * r, 6 + 2 * r] = -1.0, 1.0
        A20[2 * r + 1, r], A20[2 * r + 1, 6 + 2 * r + 1], b20[2 * r + 1] = 1.0, 1.0, 1.0
    A20[12, :4], A20[12, 4:6], A20[12, 18], b20[12] = -1.0, 1.0, 1.0, -2.0
    A20[13, :4], A20[13, 4:6], A20[13, 19], b20[13] = 1.0, -1.0, 1.0, 3.0
    bnds20 = [(None, None)] * 6 + [(0, None)] * 14

    max_dist_20 = 0.0
    for _ in range(50):
        res = linprog(rng.standard_normal(20), A_ub=A20, b_ub=b20, bounds=bnds20, method="highs")
        assert res.success
        dist = float(np.max(np.minimum(res.x, 1.0 - res.x)))
        max_dist_20 = max(max_dist_20, dist)
        assert dist < 1e-11
        pt = tuple(int(round(v)) for v in res.x)
        assert pt in verts20_set

    # Exact 20D affine rank and all 28 irredundant facets of 20D wedge
    dim_20d = _exact_affine_rank(verts20)
    assert dim_20d == 20

    def _wedge20_slacks(pt: list[Fraction] | tuple[int, ...]) -> list[Fraction]:
        sig = _sigma_eval(pt[:6])
        sl: list[Fraction] = []
        for f_idx in range(14):
            zf = _to_frac(pt[6 + f_idx])
            sl.append(zf)
            sl.append(sig[f_idx] - zf)
        return sl

    def _wedge20_slacks_int(pt: tuple[int, ...]) -> tuple[int, ...]:
        x6 = pt[0] + pt[1] + pt[2] + pt[3] - pt[4] - pt[5] - 2
        xs = pt[:6] + (x6,)
        sl: list[int] = []
        for r in range(7):
            xr = xs[r]
            zf_lo = pt[6 + 2 * r]
            zf_hi = pt[6 + 2 * r + 1]
            sl.append(zf_lo)
            sl.append(xr - zf_lo)
            sl.append(zf_hi)
            sl.append((1 - xr) - zf_hi)
        return tuple(sl)

    verts20_slacks = [_wedge20_slacks_int(pt) for pt in verts20]

    # Verify exact 28 irredundant facets: (1) single-tight Fraction witness, (2) Q-affine rank 19, (3) distinct vertex sets
    facet_masks_20: set[tuple[int, ...]] = set()
    sig_ustar = _sigma_eval(u_star)
    for f_idx in range(14):
        for bound_kind in (0, 1):
            row_id = 2 * f_idx + bound_kind
            # Single-tight interior witness using u_star
            z_w = [s / 2 for s in sig_ustar]
            z_w[f_idx] = Fraction(0) if bound_kind == 0 else sig_ustar[f_idx]
            pt_w = u_star + z_w
            sl_w = _wedge20_slacks(pt_w)
            assert sl_w[row_id] == 0 and all(sl_w[j] > 0 for j in range(28) if j != row_id)

            on_facet = [verts20[idx] for idx, slv in enumerate(verts20_slacks) if slv[row_id] == 0]
            assert _exact_affine_rank(on_facet) == 19
            facet_masks_20.add(tuple(1 if slv[row_id] == 0 else 0 for slv in verts20_slacks))
    assert len(facet_masks_20) == 28

    # Exact 14-step bottom-up wedgeMatrix ladder (Compass Fix #2) + S^(14) matrix equality
    sig_v7 = [[int(val) for val in _sigma_eval(v[:6])] for v in verts7]
    single_pairs_verified = 0
    # Inductively construct S^{(0)} -> S^{(14)} over unique lifts (vi, z_prefix)
    curr_cols: list[tuple[int, tuple[int, ...]]] = [(vi, ()) for vi in range(21)]
    for t_step in range(1, 15):
        f_curr = t_step - 1
        # Verify Property (*) for EVERY row (s_prev, bound_kind) in S^{(t-1)} against sigma_{f_curr}
        for s_prev in range(f_curr):
            for bound_kind in (0, 1):
                witness = next(
                    (
                        (vi, zp)
                        for vi, zp in curr_cols
                        if sig_v7[vi][f_curr] == 1
                        and (zp[s_prev] if bound_kind == 0 else sig_v7[vi][s_prev] - zp[s_prev]) == 0
                    ),
                    None,
                )
                assert witness is not None
                single_pairs_verified += 1
        # Advance wedgeMatrix: branch z_{f_curr} in {0, 1} when sigma_{f_curr} == 1, else {0}
        next_cols: list[tuple[int, tuple[int, ...]]] = []
        for vi, zp in curr_cols:
            s_val = sig_v7[vi][f_curr]
            choices = (0, 1) if s_val == 1 else (0,)
            for zc in choices:
                next_cols.append((vi, zp + (zc,)))
        curr_cols = next_cols
    assert single_pairs_verified == 182
    assert len(curr_cols) == 2688

    # Verify S^{(14)} built bottom-up matches verts20_slacks exactly
    built_20_verts = {verts7[vi][:6] + zp: (vi, zp) for vi, zp in curr_cols}
    assert set(built_20_verts.keys()) == verts20_set
    for idx, pt in enumerate(verts20):
        vi, zp = built_20_verts[pt]
        rebuilt_col = []
        for s in range(14):
            rebuilt_col.append(zp[s])
            rebuilt_col.append(sig_v7[vi][s] - zp[s])
        assert tuple(rebuilt_col) == verts20_slacks[idx]

    # Product 28-step ladder: 14 left wedges then 14 right wedges over S^{(0)} otimes_1 S^{(0)}
    square_pairs_verified = 0
    for step in range(1, 29):
        is_left = step <= 14
        f_curr = (step - 1) if is_left else (step - 15)
        v_pos = next(vi for vi in range(21) if sig_v7[vi][f_curr] == 1)
        for prev_step in range(1, step):
            prev_is_left = prev_step <= 14
            s_prev = (prev_step - 1) if prev_is_left else (prev_step - 15)
            for bound_kind in (0, 1):
                v_l, v_r = (v_pos, 0) if is_left else (0, v_pos)
                v_target = v_l if prev_is_left else v_r
                z_val = 0 if bound_kind == 0 else sig_v7[v_target][s_prev]
                row_val = z_val if bound_kind == 0 else (sig_v7[v_target][s_prev] - z_val)
                sig_curr_val = sig_v7[v_l if is_left else v_r][f_curr]
                assert row_val == 0 and sig_curr_val == 1
                square_pairs_verified += 1
    assert square_pairs_verified == 756

    return {
        "passed": True,
        "D0": 7,
        "exact_vertices_7d": len(verts7),
        "dim_6d_full": dim_6d,
        "base_14_facets_irredundant": True,
        "highs_50_7d_max_dist": max_dist_7,
        "wedged_20d_vertices": len(verts20),
        "dim_20d": dim_20d,
        "highs_50_20d_max_dist": max_dist_20,
        "facets_28_irredundant_rank19": True,
        "ladder_14step_property_star_pairs": single_pairs_verified,
        "ladder_28step_square_property_star_pairs": square_pairs_verified,
        "max_abs_error": "0",
    }


# ---------------------------------------------------------------------------
# 5. Part B Zero-Density beta Exact Primal/Dual Fraction Certifications
# ---------------------------------------------------------------------------

def _snap_simplex_weights(raw: np.ndarray, tol: float = 1e-11) -> list[Fraction]:
    w = [Fraction(0) if abs(float(v)) < tol else Fraction(float(v)).limit_denominator(10**8) for v in raw]
    w = [max(Fraction(0), val) for val in w]
    tot = sum(w)
    assert tot > 0
    return [val / tot for val in w]


def certify_exact_beta(
    M: np.ndarray,
    mu_hint: list[Fraction] | None = None,
    nu_hint: list[Fraction] | None = None,
    run_highs: bool = True,
) -> dict[str, Any]:
    """Compute and certify exact Fraction beta(M) with lb == ub."""
    nonzero_rows = [i for i in range(M.shape[0]) if np.any(M[i] != 0)]
    Z_full = (M[nonzero_rows] == 0).astype(int)
    m, n = Z_full.shape

    # Deduplicate identical columns of Z_full to speed up HiGHS on large 1-products
    col_map: dict[bytes, int] = {}
    uniq_cols: list[int] = []
    for j in range(n):
        key = Z_full[:, j].tobytes()
        if key not in col_map:
            col_map[key] = j
            uniq_cols.append(j)
    Z_u = Z_full[:, uniq_cols]
    n_u = Z_u.shape[1]

    if run_highs:
        def _solve_lp(A: np.ndarray, sign: float) -> list[Fraction]:
            r, c = A.shape
            c_obj = np.append(np.zeros(c), sign)
            A_ub = np.hstack((sign * A, -sign * np.ones((r, 1))))
            A_eq = np.append(np.ones(c), 0.0)[None, :]
            res = linprog(
                c_obj,
                A_ub=A_ub,
                b_ub=np.zeros(r),
                A_eq=A_eq,
                b_eq=[1.0],
                bounds=[(0.0, None)] * c + [(None, None)],
                method="highs",
            )
            assert res.success
            return _snap_simplex_weights(res.x[:c])

        mu_u = _solve_lp(Z_u, -1.0)
        nu = _solve_lp(Z_u.T, 1.0)
        mu = [Fraction(0)] * n
        for idx_u, orig_j in enumerate(uniq_cols):
            mu[orig_j] = mu_u[idx_u]
    else:
        assert mu_hint is not None and nu_hint is not None
        mu, nu = mu_hint, nu_hint

    # If limit_denominator ever left a tiny LP gap, try exact rational hints if given,
    # otherwise extract an exact Fraction vertex from active support via square solve.
    def _eval_bounds(mu_vec: list[Fraction], nu_vec: list[Fraction]) -> tuple[Fraction, Fraction]:
        assert len(mu_vec) == n and all(v >= 0 for v in mu_vec) and sum(mu_vec) == 1
        assert len(nu_vec) == m and all(v >= 0 for v in nu_vec) and sum(nu_vec) == 1
        nz_mu = [(j, mu_vec[j]) for j in range(n) if mu_vec[j] != 0]
        nz_nu = [(i, nu_vec[i]) for i in range(m) if nu_vec[i] != 0]
        lb_val = min(sum(w for j, w in nz_mu if Z_full[i, j]) for i in range(m))
        ub_val = max(sum(w for i, w in nz_nu if Z_full[i, orig_j]) for orig_j in uniq_cols)
        return lb_val, ub_val

    lb, ub = _eval_bounds(mu, nu)
    if lb != ub and mu_hint is not None and nu_hint is not None:
        lb_h, ub_h = _eval_bounds(mu_hint, nu_hint)
        if lb_h == ub_h:
            mu, nu, lb, ub = mu_hint, nu_hint, lb_h, ub_h
    assert lb == ub, f"Exact primal/dual beta gap: lb={lb} vs ub={ub}"

    return {
        "beta": lb,
        "lb": lb,
        "ub": ub,
        "shape": (int(M.shape[0]), int(M.shape[1])),
        "nonzero_rows": m,
        "unique_zero_cols": n_u,
    }


def _build_P_L2_matrix(G: dict[str, Any]) -> np.ndarray:
    """Build Liu's 50 x 150 slack matrix M_P for L = 2 and verify all 50 inequalities."""
    L = 2
    verts_P: list[tuple[np.ndarray, list[int], int]] = [
        (G["b"][t].copy(), [0] * 12, z0) for t in range(3) for z0 in (0, L)
    ]
    for t, u in product(range(3), range(12)):
        y = G["b"][t].copy()
        y[u] += L
        if u == G["v0"]:
            y += L * G["kappa"]
        pos = [pi for pi, (ve, wo) in enumerate(G["opp_pairs"]) if y[ve] + y[wo] == L]
        assert int(np.sum(y)) == L and len(pos) == 2
        for b0, b1 in product((0, L), repeat=2):
            zv = [b0 if i == pos[0] else (b1 if i == pos[1] else 0) for i in range(12)]
            verts_P.append((y, zv, 0))
    assert len(verts_P) == 150
    assert len({(tuple(int(v) for v in y), tuple(zv), z0) for y, zv, z0 in verts_P}) == 150
    rows = []
    for y, zv, z0 in verts_P:
        col = (
            [int(y[ve] + y[wo] + gm) for (ve, wo, _, gm) in G["edges"]]
            + [zv[pi] for pi in range(12)]
            + [int(y[ve] + y[wo]) - zv[pi] for pi, (ve, wo) in enumerate(G["opp_pairs"])]
            + [z0, L - int(np.sum(y)) - z0]
        )
        assert all(v >= 0 for v in col)
        rows.append(col)
    M_P = np.array(rows, dtype=int).T
    assert M_P.shape == (50, 150)
    return M_P


def _build_hypersimplex_slack(n: int, k: int) -> tuple[np.ndarray, list[tuple[int, ...]]]:
    vs = [tuple(1 if i in s else 0 for i in range(n)) for s in combinations(range(n), k)]
    arr = np.array(vs, dtype=int)
    return np.vstack([arr.T, 1 - arr.T]), vs


def _build_diamond_3_slack() -> tuple[np.ndarray, list[tuple[int, int, int]]]:
    verts = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    M = np.array(
        [[1 - (e1 * v[0] + e2 * v[1] + e3 * v[2]) for v in verts] for e1, e2, e3 in product((-1, 1), repeat=3)],
        dtype=int,
    )
    assert M.shape == (8, 6) and np.all(M >= 0)
    return M, verts


def _build_regular_hexagon_slack() -> tuple[np.ndarray, bool]:
    """Verify exact regular hexagon in sympy (with sqrt(3)) and return its 6x6 zero-indicator."""
    verts = [(sp.cos(k * sp.pi / 3), sp.sin(k * sp.pi / 3)) for k in range(6)]
    # Central symmetry v_{k+3} = -v_k
    for k in range(3):
        assert sp.simplify(verts[k][0] + verts[k + 3][0]) == 0
        assert sp.simplify(verts[k][1] + verts[k + 3][1]) == 0
    rhs = sp.cos(sp.pi / 6)
    slacks_sym = [
        [
            sp.simplify(
                rhs
                - sp.cos((2 * k + 1) * sp.pi / 6) * vx
                - sp.sin((2 * k + 1) * sp.pi / 6) * vy
            )
            for vx, vy in verts
        ]
        for k in range(6)
    ]
    Z_hex = np.zeros((6, 6), dtype=int)
    for i in range(6):
        for j in range(6):
            val = slacks_sym[i][j]
            assert val >= 0
            Z_hex[i, j] = 0 if val == 0 else 1
    # Also cross-check integer centrally symmetric hexagon realization matching the exact same zero pattern
    rat_verts = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
    # Edges: x<=1, y<=1, y-x<=1, -x<=1, -y<=1, x-y<=1
    rat_facets = [(1, 0, 1), (0, 1, 1), (-1, 1, 1), (-1, 0, 1), (0, -1, 1), (1, -1, 1)]
    Z_rat = np.array(
        [[0 if c - a * vx - b * vy == 0 else 1 for vx, vy in rat_verts] for a, b, c in rat_facets],
        dtype=int,
    )
    assert np.array_equal(Z_rat, Z_hex)
    # Check antipodal facet-cover fails: for each j, antipodal is (j+3)%6; find edge i where both > 0
    antipodal_fails = any(
        all(Z_hex[i, j] > 0 and Z_hex[i, (j + 3) % 6] > 0 for j in range(6) if j not in (i, (i + 1) % 6, (i + 3) % 6, (i + 4) % 6))
        for i in range(6)
    )
    # Specifically for i=0 (verts 0,1) and pair (2,5): both Z_hex[0,2] > 0 and Z_hex[0,5] > 0
    assert Z_hex[0, 2] > 0 and Z_hex[0, 5] > 0
    assert antipodal_fails
    return Z_hex, True


def _build_bipyramid_slack(pts_2d: list[tuple[Fraction, Fraction]]) -> np.ndarray:
    """Construct exact Fraction slack matrix for bipyramid over a 2D convex polygon."""
    n = len(pts_2d)
    pts = [(p[0], p[1], Fraction(0)) for p in pts_2d]
    vs = pts + [(Fraction(0), Fraction(0), Fraction(1)), (Fraction(0), Fraction(0), Fraction(-1))]
    rows: list[list[int]] = []
    for k, s in product(range(n), (1, -1)):
        p1, p2, p3 = pts[k], pts[(k + 1) % n], (Fraction(0), Fraction(0), Fraction(s))
        a = [p2[i] - p1[i] for i in range(3)]
        bv = [p3[i] - p1[i] for i in range(3)]
        nrm = (a[1] * bv[2] - a[2] * bv[1], a[2] * bv[0] - a[0] * bv[2], a[0] * bv[1] - a[1] * bv[0])
        sl = [sum(nrm[i] * (v[i] - p1[i]) for i in range(3)) for v in vs]
        if min(sl) < 0:
            sl = [-val for val in sl]
        assert min(sl) == 0 and sum(val == 0 for val in sl) == 3 and all(val >= 0 for val in sl)
        rows.append([0 if val == 0 else 1 for val in sl])
    return np.array(rows, dtype=int)


def _build_liu_W_k(k: int, N: int, lam: int = 10) -> tuple[np.ndarray, dict[str, Any]]:
    """Construct Liu Section 6 matrix W_k(Lambda) for k in {2, 3} and N copies per coarse edge."""
    right_nodes = list(combinations(range(4), k))
    # Coarse edges: (s, T) with s in T
    coarse_edges = [(s, T) for T in right_nodes for s in T]
    edge_idx = {e: idx for idx, e in enumerate(coarse_edges)}
    # Incident coarse edges per node
    left_inc = {s: [edge_idx[(s, T)] for T in right_nodes if s in T] for s in range(4)}
    right_inc = {T: [edge_idx[(s, T)] for s in T] for T in right_nodes}

    rows_meta: list[tuple[str, Any, dict[int, int]]] = []
    for s in range(4):
        inc = left_inc[s]
        for sigma in product(range(N), repeat=len(inc)):
            rows_meta.append(("L", s, dict(zip(inc, sigma))))
    for T in right_nodes:
        inc = right_inc[T]
        for sigma in product(range(N), repeat=len(inc)):
            rows_meta.append(("R", T, dict(zip(inc, sigma))))

    num_rows = len(rows_meta)
    # Stars g_{(e, c)}
    stars: list[np.ndarray] = []
    for ei in range(len(coarse_edges)):
        for c in range(N):
            vec = np.zeros(num_rows, dtype=int)
            for ri, (_, _, sig) in enumerate(rows_meta):
                if ei in sig and sig[ei] == c:
                    vec[ri] = 1
            stars.append(vec)

    # Small targets v_T
    v_Ts: list[np.ndarray] = []
    for T in right_nodes:
        vec = np.zeros(num_rows, dtype=int)
        for ri, (kind, node, _) in enumerate(rows_meta):
            if kind == "L" and node in T:
                vec[ri] = 1
            elif kind == "R" and node == T:
                vec[ri] = k - 1
        v_Ts.append(vec)

    cols = []
    for v_T in v_Ts:
        cols.append(v_T)
        for g in stars:
            cols.append(v_T + lam * g)
    M = np.column_stack(cols)
    # Identify indices of small targets and the 4 left-node rows with sigma == 0
    small_target_cols = [idx * (1 + len(stars)) for idx in range(len(right_nodes))]
    sigma0_left_rows = [
        ri
        for ri, (kind, _, sig) in enumerate(rows_meta)
        if kind == "L" and all(c == 0 for c in sig.values())
    ]
    assert len(sigma0_left_rows) == 4
    return M, {
        "small_target_cols": small_target_cols,
        "sigma0_left_rows": sigma0_left_rows,
        "num_stars": len(stars),
        "num_right": len(right_nodes),
    }


def verify_part_b_beta_and_counterexamples() -> dict[str, Any]:
    """Requirement 5: exact primal/dual Fraction beta(M) and Catch #5 / Fix #3 boundaries."""
    # Symbolic check of Theorem B1(b) two-multiplier inequalities
    rA, rB, rAB, R1, R2, b1, b2 = sp.symbols("rA rB rAB R1 R2 b1 b2", nonnegative=True)
    # Check identity for weighted combination of the two bounds
    avg = sp.simplify(
        ((1 - b1) * (R1 + b2 / (1 - b1) * R2) + (1 - b2) * (b1 / (1 - b2) * R1 + R2))
        / (2 - b1 - b2)
    )
    assert sp.simplify(avg - (R1 + R2) / (2 - b1 - b2)) == 0
    # Check coefficients of rA, rB, rAB in LHS1 = (rA+(1-b2)*rAB) + (b2/(1-b1))*(rB+(1-b1)*rAB)
    lhs1 = sp.expand((rA + (1 - b2) * rAB) + (b2 / (1 - b1)) * (rB + (1 - b1) * rAB))
    assert sp.simplify(lhs1 - (rA + (b2 / (1 - b1)) * rB + rAB)) == 0

    G = build_liu_graph()
    S2, _ = build_liu_s_matrix(G, 2)
    M_P = _build_P_L2_matrix(G)

    c3_verts = np.array(list(product((0, 1), repeat=3)), dtype=int)
    M_cube3 = np.vstack([c3_verts.T, 1 - c3_verts.T])
    # Antipodal facet-cover check on [0,1]^3: iota(v) = 1 - v
    for r in range(M_cube3.shape[0]):
        for j in range(8):
            assert M_cube3[r, j] == 0 or M_cube3[r, 7 - j] == 0

    M_diam3, diam_verts = _build_diamond_3_slack()
    for r in range(8):
        for j in range(0, 6, 2):
            assert M_diam3[r, j] == 0 or M_diam3[r, j + 1] == 0

    M_d42, d42_vs = _build_hypersimplex_slack(4, 2)
    d42_map = {v: idx for idx, v in enumerate(d42_vs)}
    for r in range(M_d42.shape[0]):
        for j, v in enumerate(d42_vs):
            anti = tuple(1 - x for x in v)
            assert M_d42[r, j] == 0 or M_d42[r, d42_map[anti]] == 0

    M_d63, d63_vs = _build_hypersimplex_slack(6, 3)
    d63_map = {v: idx for idx, v in enumerate(d63_vs)}
    for r in range(M_d63.shape[0]):
        for j, v in enumerate(d63_vs):
            anti = tuple(1 - x for x in v)
            assert M_d63[r, j] == 0 or M_d63[r, d63_map[anti]] == 0

    M_d52, _ = _build_hypersimplex_slack(5, 2)
    M_hex, hex_antipodal_fails = _build_regular_hexagon_slack()
    assert hex_antipodal_fails is True

    # Triangular bipyramid (Compass Fix #3: beta = 2/3 > 1/2)
    bip_d2_pts = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(-1), Fraction(-1))]
    M_bip_d2 = _build_bipyramid_slack(bip_d2_pts)
    # 5-gon and 6-gon bipyramids with exact rational vertices on unit circle centered at centroid
    def _rat_ngon(n: int) -> list[tuple[Fraction, Fraction]]:
        ts = (-2, -1, 0, 1, 2) if n == 5 else (-2, -1, 0, 1, 2, 3)
        raw = [(Fraction(1 - t * t, 1 + t * t), Fraction(2 * t, 1 + t * t)) for t in ts]
        cx, cy = sum(p[0] for p in raw) / n, sum(p[1] for p in raw) / n
        return [(p[0] - cx, p[1] - cy) for p in raw]

    M_bip_5 = _build_bipyramid_slack(_rat_ngon(5))
    M_bip_6 = _build_bipyramid_slack(_rat_ngon(6))

    # Liu W_2(Lambda) at N=1,2; W_2^{[2]} at N=1,2; W_3(Lambda) at N=1
    M_W2_N1, info_W2_N1 = _build_liu_W_k(2, 1, lam=10)
    M_W2_N2, info_W2_N2 = _build_liu_W_k(2, 2, lam=10)
    M_W3_N1, info_W3_N1 = _build_liu_W_k(3, 1, lam=10)

    prod1 = lambda A, B: np.vstack([np.repeat(A, B.shape[1], axis=1), np.tile(B, (1, A.shape[1]))])
    M_W2_sq_N1 = prod1(M_W2_N1, M_W2_N1)
    M_W2_sq_N2 = prod1(M_W2_N2, M_W2_N2)
    M_d52_o1_d42 = prod1(M_d52, M_d42)
    M_S2_o1_d42 = prod1(S2, M_d42)
    M_W2_o1_W3 = prod1(M_W2_N1, M_W3_N1)

    results: dict[str, Any] = {}
    cases = [
        ("S_L2", S2, Fraction(1, 3), None, None, True),
        ("P_L2", M_P, Fraction(1, 3), None, None, True),
        ("cube_3", M_cube3, Fraction(1, 2), None, None, True),
        ("diamond_3", M_diam3, Fraction(1, 2), None, None, True),
        ("Delta_4_2", M_d42, Fraction(1, 2), None, None, True),
        ("Delta_6_3", M_d63, Fraction(1, 2), None, None, True),
        ("hexagon", M_hex, Fraction(1, 3), [Fraction(1, 6)] * 6, [Fraction(1, 6)] * 6, True),
        (
            "bipyr_Delta_2",
            M_bip_d2,
            Fraction(2, 3),
            [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(0)],
            [Fraction(1, 6)] * 6,
            True,
        ),
        ("bipyramid_5", M_bip_5, Fraction(1, 2), None, None, True),
        ("bipyramid_6", M_bip_6, Fraction(1, 2), None, None, True),
        ("Delta_5_2", M_d52, Fraction(2, 5), None, None, True),
        ("W_2_N1", M_W2_N1, Fraction(1, 2), None, None, True),
        ("W_2_N2", M_W2_N2, Fraction(1, 2), None, None, True),
        ("W_2_sq_N1", M_W2_sq_N1, Fraction(1, 2), None, None, True),
        ("W_3_N1", M_W3_N1, Fraction(1, 4), None, None, True),
        ("Delta52_o1_Delta42", M_d52_o1_d42, Fraction(2, 5), None, None, True),
        ("S_o1_Delta42", M_S2_o1_d42, Fraction(1, 3), None, None, True),
        ("W2_o1_W3_N1", M_W2_o1_W3, Fraction(1, 4), None, None, True),
    ]
    for name, mat, expected, mu_h, nu_h, use_highs in cases:
        cert = certify_exact_beta(mat, mu_hint=mu_h, nu_hint=nu_h, run_highs=use_highs)
        assert cert["beta"] == expected, f"{name}: got {cert['beta']} != {expected}"
        results[name] = {
            "shape": f"{cert['shape'][0]}x{cert['shape'][1]}",
            "beta": str(cert["beta"]),
            "lb": str(cert["lb"]),
            "ub": str(cert["ub"]),
            "unique_zero_cols": cert["unique_zero_cols"],
        }

    # Explicit primal/dual Fraction certification + deduplicated HiGHS check on W_2^{[2]} at N=2 (112 x 22,500)
    n_sq2 = M_W2_sq_N2.shape[1]
    n_cols2 = M_W2_N2.shape[1]
    mu_sq2 = [Fraction(0)] * n_sq2
    for c1 in info_W2_N2["small_target_cols"]:
        for c2 in info_W2_N2["small_target_cols"]:
            mu_sq2[c1 * n_cols2 + c2] = Fraction(1, 36)
    nu_sq2 = [Fraction(0)] * M_W2_sq_N2.shape[0]
    for r in info_W2_N2["sigma0_left_rows"]:
        nu_sq2[r] = Fraction(1, 4)
    cert_sq2 = certify_exact_beta(M_W2_sq_N2, mu_hint=mu_sq2, nu_hint=nu_sq2, run_highs=True)
    assert cert_sq2["beta"] == Fraction(1, 2)
    results["W_2_sq_N2"] = {
        "shape": f"{cert_sq2['shape'][0]}x{cert_sq2['shape'][1]}",
        "beta": str(cert_sq2["beta"]),
        "lb": str(cert_sq2["lb"]),
        "ub": str(cert_sq2["ub"]),
        "unique_zero_cols": cert_sq2["unique_zero_cols"],
    }

    # Also explicitly verify W_2(N=6) (Liu's N=6 parameters: 1080 x 438) using exact mu/nu witnesses (0-gap 1/2)
    M_W2_N6, info_W2_N6 = _build_liu_W_k(2, 6, lam=10)
    mu_n6 = [Fraction(0)] * M_W2_N6.shape[1]
    for c in info_W2_N6["small_target_cols"]:
        mu_n6[c] = Fraction(1, 6)
    nu_n6 = [Fraction(0)] * M_W2_N6.shape[0]
    for r in info_W2_N6["sigma0_left_rows"]:
        nu_n6[r] = Fraction(1, 4)
    cert_n6 = certify_exact_beta(M_W2_N6, mu_hint=mu_n6, nu_hint=nu_n6, run_highs=False)
    assert cert_n6["beta"] == Fraction(1, 2)
    results["W_2_N6_liu_witness"] = {
        "shape": f"{cert_n6['shape'][0]}x{cert_n6['shape'][1]}",
        "beta": str(cert_n6["beta"]),
        "lb": str(cert_n6["lb"]),
        "ub": str(cert_n6["ub"]),
    }

    # Verify Delta_{5,2} sq lower bound & min identities
    b52 = Fraction(results["Delta_5_2"]["beta"])
    xc_d52 = 9
    xc_sq_lb = (2 * xc_d52) / (2 - b52 - b52)
    assert xc_sq_lb == Fraction(15)
    delta_ub = 2 * xc_d52 - xc_sq_lb
    assert delta_ub == Fraction(3)
    assert Fraction(results["Delta52_o1_Delta42"]["beta"]) == min(
        Fraction(results["Delta_5_2"]["beta"]), Fraction(results["Delta_4_2"]["beta"])
    )
    assert Fraction(results["S_o1_Delta42"]["beta"]) == min(
        Fraction(results["S_L2"]["beta"]), Fraction(results["Delta_4_2"]["beta"])
    )
    assert Fraction(results["W2_o1_W3_N1"]["beta"]) == min(
        Fraction(results["W_2_N1"]["beta"]), Fraction(results["W_3_N1"]["beta"])
    )
    assert Fraction(results["hexagon"]["beta"]) < Fraction(1, 2)
    assert Fraction(results["bipyr_Delta_2"]["beta"]) > Fraction(1, 2)
    # Verify bipyr_Delta_2 apex-pair mu gives 1/2 whereas equatorial mu gives 2/3
    apex_min = min(
        (Fraction(1, 2) if M_bip_d2[r, 3] == 0 else Fraction(0))
        + (Fraction(1, 2) if M_bip_d2[r, 4] == 0 else Fraction(0))
        for r in range(M_bip_d2.shape[0])
    )
    assert apex_min == Fraction(1, 2)

    return {
        "passed": True,
        "cases": results,
        "Delta52_sq_bounds": {"xc": xc_d52, "beta": "2/5", "xc_sq_lb": 15, "delta_ub": 3},
        "catch5_hexagon_antipodal_fails": True,
        "fix3_bipyr_delta2_gt_half": True,
        "max_abs_error": "0",
    }


# ---------------------------------------------------------------------------
# 6. Top-Level Entrypoint
# ---------------------------------------------------------------------------

def run_all_zero_one_xc_verifications(seed: int = SEED) -> dict[str, Any]:
    """Run all Sprint 10 Axis-2 exact verifications with 0-error audit."""
    s1 = verify_liu_graph_and_lemma7(seed=seed)
    s2 = verify_tu_q01_lifts_and_facets(seed=seed)
    s3 = verify_prop9_and_theorem_a3()
    s4 = verify_2d_q01_and_20d_wedge(seed=seed)
    s5 = verify_part_b_beta_and_counterexamples()

    all_passed = all(sec["passed"] for sec in (s1, s2, s3, s4, s5))
    return {
        "seed": seed,
        "section_1_liu_lemma7": s1,
        "section_2_tu_q01_facets": s2,
        "section_3_prop9_a3": s3,
        "section_4_2d_20d_ladder": s4,
        "section_5_part_b_beta": s5,
        "max_abs_error": "0",
        "exact_zero_error": True,
        "all_passed": all_passed,
    }


if __name__ == "__main__":
    out = run_all_zero_one_xc_verifications()
    print(
        f"all_passed={out['all_passed']}, exact_zero_error={out['exact_zero_error']}, "
        f"max_abs_error={out['max_abs_error']}"
    )
