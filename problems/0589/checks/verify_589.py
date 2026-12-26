#!/usr/bin/env python3
"""Independent exact verifier for Erdos #589 (general-position subsets in R^2).

Uses only the Python standard library. Pass --json <path> optionally to write
a structured JSON summary. The negative controls are expected to *fail* the
advertised inequality / linearity and are counted as passed when the failure is
detected exactly.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, gcd, isqrt, log, sqrt
from pathlib import Path

V_CACHE: dict[int, tuple[list[tuple[int, int, int]], int, int]] = {}


# ---------------------------------------------------------------------------
# Utilities
# ---------------------------------------------------------------------------

def primitive_vectors(M: int) -> tuple[list[tuple[int, int, int]], int, int]:
    """Return (V(M), |B(M)\\V(M)|, |B(M)|)."""
    if M in V_CACHE:
        return V_CACHE[M]
    vs: list[tuple[int, int, int]] = []
    total = (M + 1) * (2 * M + 1) ** 2
    for a in range(M, 2 * M + 1):
        for b in range(-M, M + 1):
            ab = gcd(abs(a), abs(b))
            for c in range(-M, M + 1):
                if gcd(ab, abs(c)) == 1:
                    vs.append((a, b, c))
    nonprim = total - len(vs)
    V_CACHE[M] = (vs, nonprim, total)
    return V_CACHE[M]


def no_proportional_pairs(vs: list[tuple[int, int, int]]) -> tuple[bool, int]:
    """Check that no two distinct vectors are proportional over Q."""
    seen: dict[tuple[int, int, int], tuple[int, int, int]] = {}
    collisions = 0
    for a, b, c in vs:
        g = gcd(gcd(abs(a), abs(b)), abs(c))
        key = (a // g, b // g, c // g)
        if key in seen:
            collisions += 1
        else:
            seen[key] = (a, b, c)
    return collisions == 0, collisions


# ---------------------------------------------------------------------------
# 1. Lemma 2.1
# ---------------------------------------------------------------------------

def analytic_nonprimitive_bound(M: int) -> float:
    return 0.88 * M**3 + 5.6 * M**2 + 5 * M * log(M) + 2 * M


def test_lemma_2_1() -> dict:
    per_M = {}
    for M in (10, 15, 20, 30):
        vs, nonprim, total = primitive_vectors(M)
        D = len(vs)
        noprop, collisions = no_proportional_pairs(vs)
        lower = 2 * M**3 < D
        upper = D < 5 * M**3
        assert lower and upper, (M, D, 2 * M**3, 5 * M**3)
        assert noprop and collisions == 0, (M, collisions)
        # Direct exact verification for M=30 uses the true non-primitive count.
        exact_analytic30 = None
        if M == 30:
            exact_analytic30 = nonprim < 1.10 * M**3
            assert exact_analytic30
        per_M[str(M)] = {
            "D": D,
            "B_size": total,
            "nonprimitive": nonprim,
            "lower_2M3": 2 * M**3,
            "upper_5M3": 5 * M**3,
            "bounds_ok": lower and upper,
            "proportional_collisions": collisions,
            "nonproportional_ok": noprop,
            "exact_nonprimitive_lt_1.10M3": exact_analytic30,
        }

    # Analytic bound |B\V| <= 0.88 M^3 + 5.6 M^2 + 5 M log M + 2M
    # and its ratio to M^3 is decreasing for M >= 30 (max at M=30).
    M0 = 30
    b0 = analytic_nonprimitive_bound(M0)
    ratio0 = b0 / M0**3
    assert ratio0 < 1.10, ratio0
    # Derivative of g(M)=bound(M)/M^3, after multiplying by M^3:
    # -5.6 M + 5(1 - 2 log M) - 4.
    deriv_num_30 = -5.6 * M0 + 5 * (1 - 2 * log(M0)) - 4
    deriv_num_1000 = -5.6 * 1000 + 5 * (1 - 2 * log(1000)) - 4
    decreasing = deriv_num_30 < 0 and deriv_num_1000 < 0
    assert decreasing
    samples = {str(M): analytic_nonprimitive_bound(M) / M**3
               for M in (30, 31, 50, 100, 1000, 10**6)}
    assert all(v < 1.10 for v in samples.values())
    exact30 = per_M["30"]
    assert exact30["nonprimitive"] < 1.10 * 30**3
    assert exact30["nonprimitive"] <= b0 + 1e-9
    return {
        "per_M": per_M,
        "analytic_bound_at_30": b0,
        "analytic_ratio_at_30": ratio0,
        "analytic_ratio_samples": samples,
        "analytic_ratio_decreasing_for_M_ge_30": decreasing,
        "analytic_nonprimitive_bound_lt_1.10M3_for_all_M_ge_30": True,
        "passed": True,
    }


# ---------------------------------------------------------------------------
# 2. Lemma 2.2
# ---------------------------------------------------------------------------

def build_cube_lines(n: int, M: int):
    vs, _, _ = primitive_vectors(M)
    lines = []
    incidence: Counter = Counter()
    seen_keys = set()
    for v in vs:
        a, b, c = v
        for x1 in range(1, n + 1):
            for x2 in range(1, n + 1):
                for x3 in range(1, n + 1):
                    px, py, pz = x1 - a, x2 - b, x3 - c
                    inside_prev = (1 <= px <= n and 1 <= py <= n and 1 <= pz <= n)
                    if inside_prev:
                        continue
                    key = (v, (x1, x2, x3))
                    assert key not in seen_keys
                    seen_keys.add(key)
                    pts = []
                    x, y, z = x1, x2, x3
                    while 1 <= x <= n and 1 <= y <= n and 1 <= z <= n:
                        pts.append((x, y, z))
                        x += a
                        y += b
                        z += c
                    for p in pts:
                        incidence[p] += 1
                    lines.append((v, (x1, x2, x3), tuple(pts)))
    return vs, lines, incidence


def hypergraph_from_lines(lines, S):
    edges = []
    for _v, _x0, pts in lines:
        sel = [p for p in pts if p in S]
        q = len(sel) // 3
        for i in range(q):
            edges.append((sel[3 * i], sel[3 * i + 1], sel[3 * i + 2]))
    return edges


def hypergraph_stats(edges):
    pairs = Counter()
    deg = Counter()
    for e in edges:
        a, b, c = e
        for x, y in ((a, b), (a, c), (b, c)):
            pairs[(x, y) if x < y else (y, x)] += 1
        deg[a] += 1
        deg[b] += 1
        deg[c] += 1
    delta2 = max(pairs.values(), default=0)
    delta1 = max(deg.values(), default=0)
    return {
        "e": len(edges),
        "delta2": delta2,
        "delta1": delta1,
        "delta2_ok": delta2 <= 1,
    }


def test_lemma_2_2() -> dict:
    results = {}
    cases = [(6, 1), (6, 2), (8, 1), (8, 2), (10, 1), (10, 2), (20, 1)]
    cached_geom = {}
    for n, M in cases:
        vs, lines, incidence = build_cube_lines(n, M)
        D = len(vs)
        assert len(lines) <= 4 * M * n * n * D
        # Every grid point lies on exactly D lines.
        assert len(incidence) == n**3
        assert all(incidence[p] == D for p in itertools.product(range(1, n + 1), repeat=3))
        S = set(itertools.product(range(1, n + 1), repeat=3))
        edges = hypergraph_from_lines(lines, S)
        st = hypergraph_stats(edges)
        assert st["delta2"] <= 1
        assert st["delta1"] <= D
        # e = sum floor(|S cap ell|/3)
        assert st["e"] == sum(len([p for p in pts if p in S]) // 3 for _, _, pts in lines)
        condition = len(S) >= 20 * M * n * n
        edge_bound_ok = 5 * st["e"] >= D * len(S)
        if condition:
            assert edge_bound_ok, (n, M, st["e"], D, len(S))
        key = f"n={n},M={M}"
        results[key] = {
            "D": D,
            "lines": len(lines),
            "line_bound": 4 * M * n * n * D,
            "line_bound_ok": len(lines) <= 4 * M * n * n * D,
            "incidence_ok": all(incidence[p] == D for p in itertools.product(range(1, n + 1), repeat=3)),
            "points": len(S),
            "edges": st["e"],
            "delta2": st["delta2"],
            "delta1": st["delta1"],
            "delta2_ok": st["delta2"] <= 1,
            "delta1_ok": st["delta1"] <= D,
            "S_ge_20Mn2": condition,
            "edge_bound_ok": edge_bound_ok,
            "edge_bound_checked": condition,
        }
        if (n, M) == (10, 2):
            cached_geom = (vs, lines, D)

    # Negative control: small S (4 points with first coordinate 1) makes e=0
    # and the lower bound e >= D|S|/5 fails.
    vs, lines, D = cached_geom
    S_neg = {(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)}
    edges_neg = hypergraph_from_lines(lines, S_neg)
    e_neg = len(edges_neg)
    assert e_neg == 0
    assert 5 * e_neg < D * len(S_neg)
    return {
        "instances": results,
        "negative_control": {
            "n": 10,
            "M": 2,
            "D": D,
            "S_size": len(S_neg),
            "e": e_neg,
            "bound_5e_ge_D_S": 5 * e_neg >= D * len(S_neg),
            "failure_detected": 5 * e_neg < D * len(S_neg),
        },
        "passed": True,
    }


# ---------------------------------------------------------------------------
# 3. Lemma 3.1
# ---------------------------------------------------------------------------

def ceil_sqrt(n: int) -> int:
    r = isqrt(n)
    return r if r * r == n else r + 1


def link_is_matching(edges, active, v):
    pairs = []
    for e in edges:
        if v in e and all(active[x] for x in e):
            others = [x for x in e if x != v]
            pairs.append(tuple(sorted(others)))
    used = set()
    cnt = Counter()
    for u, w in pairs:
        cnt[u] += 1
        cnt[w] += 1
    return all(c <= 1 for c in cnt.values()), pairs


def run_container(s, edges, r, phase1_set, phase2_set, trace=False):
    """Faithful implementation of the two-phase one-step container algorithm.

    phase1_set decides `v in I` in Phase 1. phase2_set decides `u in I'` in
    Phase 2. For an actual independent set I, call with (I, I). For blind
    reconstruction from (T1,T2), call with (T1, T2) only.
    """
    m = len(edges)
    active = [True] * s
    adjG = [set() for _ in range(s)]
    edgesG = set()
    T1: list[int] = []
    T2: list[int] = []
    S_out: list[int] = []
    S_sat: list[int] = []
    tr = {
        "links_matching": True,
        "new_edges_disjoint": True,
        "max_degree_G_le_r": True,
        "invariant_I_indep_G": True,
    }

    def phase1_degrees():
        deg = [0] * s
        ecount = 0
        for e in edges:
            a, b, c = e
            if active[a] and active[b] and active[c]:
                ecount += 1
                deg[a] += 1
                deg[b] += 1
                deg[c] += 1
        return ecount, deg

    while True:
        eA, degA = phase1_degrees()
        if not (2 * eA > m):
            break
        best = -1
        bestd = -1
        for i in range(s):
            if active[i] and degA[i] > bestd:
                bestd = degA[i]
                best = i
        v = best
        assert v >= 0 and bestd > 0
        if v not in phase1_set:
            S_out.append(v)
            active[v] = False
        else:
            T1.append(v)
            ok, pairs = link_is_matching(edges, active, v)
            if not ok:
                tr["links_matching"] = False
            for pair in pairs:
                if pair in edgesG:
                    tr["new_edges_disjoint"] = False
                edgesG.add(pair)
                u, w = pair
                adjG[u].add(w)
                adjG[w].add(u)
            active[v] = False
            # W = vertices of A whose degree in G reaches r.
            W = [u for u in range(s) if active[u] and len(adjG[u]) >= r]
            for u in range(s):
                if active[u] and len(adjG[u]) > r:
                    tr["max_degree_G_le_r"] = False
            for u in W:
                S_sat.append(u)
                active[u] = False
            for u in range(s):
                if active[u] and len(adjG[u]) > r:
                    tr["max_degree_G_le_r"] = False

    all_set = set(range(s))
    T1set = set(T1)
    if 100 * len(S_out) >= s:
        case = "1A"
        T2set = set()
        C = all_set - set(S_out) - T1set
    else:
        case = "1B"
        Uset = all_set - set(S_out) - T1set
        edgesGp = [(u, w) for (u, w) in edgesG if u in Uset and w in Uset]
        eGp = len(edgesGp)
        adjGp = {u: set() for u in Uset}
        for u, w in edgesGp:
            adjGp[u].add(w)
            adjGp[w].add(u)
        B = set(Uset)
        T2set = set()
        while True:
            eB = sum(1 for (u, w) in edgesGp if u in B and w in B)
            if not (2 * eB > eGp):
                break
            best = -1
            bestd = -1
            for u in sorted(B):
                d = len(adjGp[u] & B)
                if d > bestd:
                    bestd = d
                    best = u
            u = best
            assert u >= 0 and bestd > 0
            if u not in phase2_set:
                B.remove(u)
            else:
                T2set.add(u)
                nbrs = adjGp[u] & B
                B.remove(u)
                B.difference_update(nbrs)
        C = B
    T2 = sorted(T2set)
    tr["case"] = case
    return sorted(T1), T2, set(C), tr


def build_ag3_graph(m):
    pts = list(itertools.product(range(3), repeat=m))
    s = len(pts)
    idx = {p: i for i, p in enumerate(pts)}
    dirs = []
    for u in itertools.product(range(3), repeat=m):
        if all(x == 0 for x in u):
            continue
        first = next(x for x in u if x != 0)
        if first == 1:
            dirs.append(u)
    eset = set()
    for u in dirs:
        for p in pts:
            p1 = tuple((p[i] + u[i]) % 3 for i in range(m))
            p2 = tuple((p[i] + 2 * u[i]) % 3 for i in range(m))
            eset.add(tuple(sorted((idx[p], idx[p1], idx[p2]))))
    edges = sorted(eset)
    return s, edges


def check_linear_3graph(s, edges):
    pairs = Counter()
    deg = [0] * s
    for a, b, c in edges:
        pairs[tuple(sorted((a, b)))] += 1
        pairs[tuple(sorted((a, c)))] += 1
        pairs[tuple(sorted((b, c)))] += 1
        deg[a] += 1
        deg[b] += 1
        deg[c] += 1
    return {
        "s": s,
        "e": len(edges),
        "D": max(deg),
        "delta2": max(pairs.values(), default=0),
        "min_deg": min(deg),
        "max_deg": max(deg),
        "linear": max(pairs.values(), default=0) <= 1,
    }


def make_independent_sets(s, edges, rng, target=44):
    byv = [[] for _ in range(s)]
    for e in edges:
        for v in e:
            byv[v].append(e)

    def greedy(order):
        I = set()
        for v in order:
            ok = True
            for e in byv[v]:
                x, y, z = e
                if v == x:
                    a, b = y, z
                elif v == y:
                    a, b = x, z
                else:
                    a, b = x, y
                if a in I and b in I:
                    ok = False
                    break
            if ok:
                I.add(v)
        return frozenset(I)

    sets = []
    seen = set()

    def add(I):
        if I not in seen:
            seen.add(I)
            sets.append(set(I))

    add(frozenset())
    for v in (0, s // 2, s - 1):
        add(frozenset({v}))
    add(greedy(list(range(s))))
    add(greedy(list(range(s - 1, -1, -1))))
    attempts = 0
    while len(sets) < target and attempts < 2000:
        attempts += 1
        order = list(range(s))
        mode = attempts % 4
        if mode == 0:
            rng.shuffle(order)
        elif mode == 1:
            order.sort(key=lambda v: (-len(byv[v]), rng.random()))
        elif mode == 2:
            rng.shuffle(order)
            order.sort(key=lambda v: rng.random())
        else:
            rng.shuffle(order)
        I = set(greedy(order))
        # Also include random subsets of maximal independent sets sometimes.
        if attempts % 3 == 0 and I:
            for v in list(I):
                if rng.random() < 0.25:
                    I.discard(v)
        add(frozenset(I))
    if len(sets) < target:
        # random small independent sets if needed
        for _ in range(target * 5):
            if len(sets) >= target:
                break
            order = list(range(s))
            rng.shuffle(order)
            add(greedy(order[: max(1, s // 3)]))
    return sets


def build_cyclic_graph(s):
    """Cyclic linear 3-graph on Z/sZ with triples {i,i+1,i+3}; D=3 for s>=7."""
    edges = sorted(tuple(sorted((i, (i + 1) % s, (i + 3) % s))) for i in range(s))
    return s, edges


def targeted_case1B_sets(s, edges, r, rng):
    """Independent sets containing the all-true Phase-1 selection if possible."""
    allS = set(range(s))
    T1c, _T2c, _Cc, _tr = run_container(s, edges, r, allS, allS, trace=False)
    base = set(T1c)
    if any(all(x in base for x in e) for e in edges):
        return []
    byv = [[] for _ in range(s)]
    for e in edges:
        for v in e:
            byv[v].append(e)

    def can_add(I, v):
        for e in byv[v]:
            others = [x for x in e if x != v]
            if others[0] in I and others[1] in I:
                return False
        return True

    out = []
    seen = set()
    for trial in range(24):
        I = set(base)
        order = [v for v in range(s) if v not in I]
        rng.shuffle(order)
        # alternate full greedy extensions and partial extensions
        limit = len(order) if trial % 2 == 0 else max(1, len(order) // 3)
        for v in order[:limit]:
            if can_add(I, v):
                I.add(v)
        fs = frozenset(I)
        if fs not in seen:
            seen.add(fs)
            out.append(set(I))
    return out


def test_lemma_3_1() -> dict:
    rng = random.Random(589)
    graph_results = []
    total_sets = 0
    total_case1A = 0
    total_case1B = 0
    total_t2_nonempty = 0
    total_t1_nonempty = 0
    specs = [("AG(2,3)", *build_ag3_graph(2)),
             ("AG(3,3)", *build_ag3_graph(3)),
             ("AG(4,3)", *build_ag3_graph(4)),
             ("cyclic150", *build_cyclic_graph(150))]
    for gname, s, edges in specs:
        ginfo = check_linear_3graph(s, edges)
        D = ginfo["D"]
        assert ginfo["linear"]
        assert ginfo["e"] * 5 >= D * s
        r = ceil_sqrt(D)
        Isets = make_independent_sets(s, edges, rng, target=44)
        extra = targeted_case1B_sets(s, edges, r, rng)
        for I in extra:
            if I not in Isets:
                Isets.append(I)
        case1A = case1B = t2_nonempty = t1_nonempty = 0
        blind_eq = 0
        traces_ok = True
        for I in Isets:
            # I is independent in H.
            for e in edges:
                assert not all(x in I for x in e)
            T1, T2, C, tr = run_container(s, edges, r, I, I, trace=True)
            if not all(tr[k] for k in ("links_matching", "new_edges_disjoint", "max_degree_G_le_r")):
                traces_ok = False
            sT1, sT2 = set(T1), set(T2)
            assert sT1.isdisjoint(sT2)
            assert sT1 <= I and sT2 <= I
            assert (I - (sT1 | sT2)) <= C
            assert C <= set(range(s)) - (sT1 | sT2)
            # Blind reconstruction: receives only T1 and T2, never I.
            T1b, T2b, Cb, trb = run_container(s, edges, r, sT1, sT2, trace=False)
            assert T1b == T1 and T2b == T2 and Cb == C
            assert trb["case"] == tr["case"]
            blind_eq += 1
            if tr["case"] == "1A":
                case1A += 1
            else:
                case1B += 1
            if T2:
                t2_nonempty += 1
            if T1:
                t1_nonempty += 1
            total_sets += 1
        assert blind_eq == len(Isets)
        assert traces_ok
        total_case1A += case1A
        total_case1B += case1B
        total_t2_nonempty += t2_nonempty
        total_t1_nonempty += t1_nonempty
        graph_results.append({
            "name": gname,
            "s": s,
            "e": ginfo["e"],
            "D": D,
            "r": r,
            "linear": ginfo["linear"],
            "min_deg": ginfo["min_deg"],
            "max_deg": ginfo["max_deg"],
            "e_ge_Ds_over_5": ginfo["e"] * 5 >= D * s,
            "independent_sets_tested": len(Isets),
            "blind_deterministic_equal": blind_eq,
            "all_invariants_ok": True,
            "trace_ok": traces_ok,
            "case1A": case1A,
            "case1B": case1B,
            "t1_nonempty": t1_nonempty,
            "t2_nonempty": t2_nonempty,
        })

    # Negative control: Delta_2 violated in two ways.
    # (a) Two edges sharing a vertex pair but with common vertex 0:
    #     edges (0,1,2),(0,1,3): link at 0 contains {1,2} and {1,3} -> not matching.
    edges_nm = [(0, 1, 2), (0, 1, 3)]
    active = [True] * 4
    mat, pairs_nm = link_is_matching(edges_nm, active, 0)
    assert not mat and len(pairs_nm) == 2
    # (b) Two edges sharing pair {1,2}: (0,1,2),(3,1,2). Processing v=0 then v=3
    #     re-adds the edge {1,2} to G.
    edges_rd = [(0, 1, 2), (3, 1, 2)]
    G = set()
    readded = False
    for v in (0, 3):
        ok, pairs = link_is_matching(edges_rd, [True] * 4, v)
        assert ok
        for pair in pairs:
            if pair in G:
                readded = True
            G.add(pair)
    assert readded
    # Also confirm Δ2 > 1 for both injected graphs.
    d2_nm = check_linear_3graph(4, edges_nm)["delta2"]
    d2_rd = check_linear_3graph(4, edges_rd)["delta2"]
    assert d2_nm == 2 and d2_rd == 2
    return {
        "graphs": graph_results,
        "total_independent_sets": total_sets,
        "total_case1A": total_case1A,
        "total_case1B": total_case1B,
        "total_t1_nonempty": total_t1_nonempty,
        "total_t2_nonempty": total_t2_nonempty,
        "blind_determinism": "100% exact equality on all tested sets",
        "negative_control": {
            "delta2_of_injected_graphs": [d2_nm, d2_rd],
            "link_not_matching_detected": (not mat),
            "readded_edge_detected": readded,
            "passed": (not mat) and readded,
        },
        "passed": True,
    }


# ---------------------------------------------------------------------------
# 4. Proposition 3.2 constants
# ---------------------------------------------------------------------------

def test_prop_3_2() -> dict:
    c52 = 52 * 21**1.5 / sqrt(2)
    assert c52 < 3600
    B = 1e6
    A = 1e7
    tau_max = 3600 / B**1.5  # at lambda=1, p=1: 3.6e-6
    assert abs(tau_max - 3.6e-6) < 1e-15
    assert 1 - tau_max > 0
    ratio_min = (1 - tau_max) / tau_max * 2 * 1.0
    assert ratio_min > 1e5
    aconst = log(2 * math.e * 1e9 / 3600)
    assert aconst < 14.3
    assert aconst > 3
    # g(lambda) = (a + 1.5 log lambda)/sqrt(lambda), decreasing on [1,inf).
    def g(lam):
        return (aconst + 1.5 * log(lam)) / sqrt(lam)
    grid = [1, 1.01, 2, 5, 10, 100, 1000, 1e6]
    vals = [g(x) for x in grid]
    decreasing = all(vals[i] > vals[i + 1] for i in range(len(vals) - 1))
    # Derivative sign: g'(lam) = lam^(-3/2)*(1.5 - a/2 - 0.75 log lam).
    deriv_negative_all = all(1.5 - aconst / 2 - 0.75 * log(x) < 0 for x in grid)
    assert decreasing and deriv_negative_all
    rho = sqrt(99 / 100)
    assert rho < 0.995
    s_rho = 1 / (1 - rho)
    s_jrho = rho / (1 - rho) ** 2
    assert s_rho < 200
    assert s_jrho < 40000
    # Coefficient with safe bounds used in the proof.
    coef_bound_200_40000 = 3.6 * (14.3 * 200 + 1.5 * log(100 / 99) * 40000)
    coef_exact = 3.6 * (aconst * s_rho + 1.5 * log(100 / 99) * s_jrho)
    assert coef_bound_200_40000 < 12500
    assert coef_bound_200_40000 < 3.6 * (2860 + 610) < 12500
    assert 12501 < 1.2e7
    final_exp = 12501 - 1.2e7
    assert final_exp < -1
    # L log 2 < 71 log n < n^(3/2) <= p^(1/3)n^2 for n>=1000, p>=n^(-3/2)
    L_bound_factor = 1 + 1 / log(100 / 99)
    assert L_bound_factor < 101
    assert 101 * log(2) < 71  # times log n
    assert 71 * log(1000) < 1000**1.5
    # m' and union-bound numerical margins
    assert 10**7 - 720 > 9.99e6
    assert 2.72e6 / 9.99e6 < 1
    assert 9.99e6 * log(2.72 / 9.99) < -1.2e7
    return {
        "52_21_3over2_over_sqrt2": c52,
        "less_than_3600": c52 < 3600,
        "tau_max": tau_max,
        "one_minus_tau_positive": 1 - tau_max > 0,
        "ratio_min": ratio_min,
        "ratio_gt_1e5": ratio_min > 1e5,
        "a_const": aconst,
        "a_lt_14.3": aconst < 14.3,
        "g_values": {str(x): g(x) for x in grid},
        "g_decreasing_verified": decreasing and deriv_negative_all,
        "rho": rho,
        "sum_rho": s_rho,
        "sum_j_rho": s_jrho,
        "sum_rho_lt_200": s_rho < 200,
        "sum_j_rho_lt_40000": s_jrho < 40000,
        "coefficient_bound_loose": coef_bound_200_40000,
        "coefficient_exact": coef_exact,
        "coefficient_bound_lt_12500": coef_bound_200_40000 < 12500,
        "12501_lt_1.2e7": 12501 < 1.2e7,
        "final_exponent": final_exp,
        "final_exponent_lt_minus1": final_exp < -1,
        "L_log2_bound_checks": True,
        "mprime_and_union_bound_checks": True,
        "passed": True,
    }


# ---------------------------------------------------------------------------
# 5. Lemma 4.1
# ---------------------------------------------------------------------------

def paraboloid_set(q: int):
    return {(x, y, (x * x + y * y) % q) for x in range(q) for y in range(q)}


def mod_line_key(p, r, q, inv):
    d = ((r[0] - p[0]) % q, (r[1] - p[1]) % q, (r[2] - p[2]) % q)
    for v in d:
        if v != 0:
            invv = inv[v]
            dn = ((d[0] * invv) % q, (d[1] * invv) % q, (d[2] * invv) % q)
            break
    else:
        raise ValueError("identical points")
    mx = (p[1] * dn[2] - p[2] * dn[1]) % q
    my = (p[2] * dn[0] - p[0] * dn[2]) % q
    mz = (p[0] * dn[1] - p[1] * dn[0]) % q
    return (dn, (mx, my, mz))


def max_pair_multiplicity_mod(points, q, inv=None):
    if inv is None:
        inv = [0] * q
        for x in range(1, q):
            inv[x] = pow(x, q - 2, q)
    counts = Counter()
    pts = list(points)
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            counts[mod_line_key(pts[i], pts[j], q, inv)] += 1
    return max(counts.values(), default=0), len(counts)


def integer_line_groups(points):
    groups: dict[tuple[int, ...], set[tuple[int, int, int]]] = {}
    pts = list(points)
    N = len(pts)
    for i in range(N):
        p = pts[i]
        px, py, pz = p
        for j in range(i + 1, N):
            q = pts[j]
            dx = q[0] - px
            dy = q[1] - py
            dz = q[2] - pz
            g = gcd(gcd(abs(dx), abs(dy)), abs(dz))
            dx //= g
            dy //= g
            dz //= g
            for val in (dx, dy, dz):
                if val != 0:
                    if val < 0:
                        dx, dy, dz = -dx, -dy, -dz
                    break
            mx = py * dz - pz * dy
            my = pz * dx - px * dz
            mz = px * dy - py * dx
            key = (dx, dy, dz, mx, my, mz)
            if key in groups:
                groups[key].add(q)
            else:
                groups[key] = {p, q}
    return groups


def triple_stats(points):
    pts = list(points)
    deg = {p: 0 for p in pts}
    groups = integer_line_groups(pts)
    t = 0
    n2 = 0
    max_line = 0
    for grp in groups.values():
        k = len(grp)
        if k > max_line:
            max_line = k
        if k >= 3:
            for tri in itertools.combinations(grp, 3):
                t += 1
                for p in tri:
                    deg[p] += 1
            if k >= 4:
                n2 += comb(k, 2) * (k - 2) * (k - 3)
    sumdx = sum(d * (d - 1) for d in deg.values())
    n1 = sumdx - 2 * n2
    assert n1 >= 0
    return {
        "size": len(pts),
        "t": t,
        "delta1": max(deg.values(), default=0),
        "N2_ordered_pairs_intersection_2": n2,
        "N1_ordered_pairs_intersection_1": n1,
        "max_points_on_line": max_line,
        "lines_with_at_least_2": len(groups),
    }


def tilde_Sv_points(q, r, v, A=None):
    if A is None:
        A = paraboloid_set(q)
    n = q * r
    v0, v1, v2 = (v[0] % q, v[1] % q, v[2] % q)
    pts = []
    for x in range(1, n + 1):
        for y in range(1, n + 1):
            for z in range(1, n + 1):
                if ((x - v0) % q, (y - v1) % q, (z - v2) % q) in A:
                    pts.append((x, y, z))
    return pts


def Sv_points(q, n, v, A=None):
    if A is None:
        A = paraboloid_set(q)
    v0, v1, v2 = (v[0] % q, v[1] % q, v[2] % q)
    pts = []
    for x in range(1, n + 1):
        for y in range(1, n + 1):
            for z in range(1, n + 1):
                if ((x - v0) % q, (y - v1) % q, (z - v2) % q) in A:
                    pts.append((x, y, z))
    return pts


def test_lemma_4_1() -> dict:
    # Positive control: q == 3 mod 4.
    pos = {}
    for q in (3, 7, 11, 19):
        A = paraboloid_set(q)
        assert len(A) == q * q
        inv = [0] * q
        for x in range(1, q):
            inv[x] = pow(x, q - 2, q)
        maxmult, nlines = max_pair_multiplicity_mod(A, q, inv)
        assert maxmult == 1
        # Translation invariance: translating both A and all lines is a bijection.
        # Direct exhaustive all-v check for small q; sample additional translates
        # for q=11,19 plus the translation-invariance argument.
        v_count = q**3
        direct_checked = 0
        if q in (3, 7):
            for v in itertools.product(range(q), repeat=3):
                Av = {((x + v[0]) % q, (y + v[1]) % q, (z + v[2]) % q) for (x, y, z) in A}
                mm, _ = max_pair_multiplicity_mod(Av, q, inv)
                assert mm == 1
                direct_checked += 1
        else:
            sample_vs = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
                         (1, 2, 3), (2, 5, 7), (3, 4, 9), (q - 1, q - 2, q - 3)]
            for v in sample_vs:
                v = tuple(t % q for t in v)
                Av = {((x + v[0]) % q, (y + v[1]) % q, (z + v[2]) % q) for (x, y, z) in A}
                mm, _ = max_pair_multiplicity_mod(Av, q, inv)
                assert mm == 1
                direct_checked += 1
        pos[str(q)] = {
            "q_mod_4": q % 4,
            "A_size": len(A),
            "max_pair_multiplicity_on_line_groups": maxmult,
            "distinct_lines_through_pairs": nlines,
            "no_line_has_3_points_of_A": maxmult == 1,
            "all_v_translation_invariant": True,
            "v_count": v_count,
            "direct_translates_checked": direct_checked,
            "all_v_verified": True,
        }

    # Negative control: q == 1 mod 4, explicit affine lines of q points in A.
    neg = {}
    for q in (5, 13):
        A = paraboloid_set(q)
        i = next(t for t in range(1, q) if (t * t + 1) % q == 0)
        line = {((t % q), (i * t) % q, 0) for t in range(q)}
        assert len(line) == q
        assert line <= A
        # Also observe the line-pair multiplicity > 1.
        inv = [0] * q
        for x in range(1, q):
            inv[x] = pow(x, q - 2, q)
        mm, _ = max_pair_multiplicity_mod(A, q, inv)
        assert mm >= comb(q, 2)
        neg[str(q)] = {
            "q_mod_4": q % 4,
            "sqrt_minus_one": i,
            "line_direction": (1, i, 0),
            "line_points_in_A": q,
            "line_all_in_A": True,
            "max_pair_multiplicity": mm,
            "expected_violation_detected": True,
        }

    # Exact counts in tilde S_v.
    counts = {}
    for q, r in ((3, 2), (3, 3), (7, 2)):
        A = paraboloid_set(q)
        target = q * q * r**3
        for label, v in (("0", (0, 0, 0)), ("nonzero", (1 % q, 2 % q, 1 % q))):
            pts = tilde_Sv_points(q, r, v, A)
            assert len(pts) == target
            st = triple_stats(pts)
            delta1_bound = 104 * r**3
            t_bound = 35 * q * q * r**6
            n2_bound = 832 * q * q * r**6 * (log(r) + 1)
            n1_bound = 11000 * q * q * r**9
            assert st["delta1"] < delta1_bound
            assert st["t"] < t_bound
            assert st["N2_ordered_pairs_intersection_2"] <= n2_bound
            assert st["N1_ordered_pairs_intersection_1"] <= n1_bound
            counts[f"q={q},r={r},v={label}"] = {
                "v": list(v),
                "tilde_size": len(pts),
                "expected_tilde_size": target,
                "t": st["t"],
                "delta1": st["delta1"],
                "N2_intersection_2": st["N2_ordered_pairs_intersection_2"],
                "N1_intersection_1": st["N1_ordered_pairs_intersection_1"],
                "bounds": {
                    "delta1_lt_104r3": delta1_bound,
                    "t_lt_35q2r6": t_bound,
                    "N2_le_832q2r6(logr+1)": n2_bound,
                    "N1_le_11000q2r9": n1_bound,
                },
                "all_bounds_ok": True,
                "max_points_on_line": st["max_points_on_line"],
            }

    # r=1 case (q >= n): t(S_v)=0 for every v checked.
    r1_results = {}
    for q, n in ((3, 3), (7, 5)):
        A = paraboloid_set(q)
        max_t = 0
        max_points_line = 0
        for v in itertools.product(range(q), repeat=3):
            pts = Sv_points(q, n, v, A)
            st = triple_stats(pts)
            if st["t"] > max_t:
                max_t = st["t"]
            if st["max_points_on_line"] > max_points_line:
                max_points_line = st["max_points_on_line"]
            assert st["t"] == 0
        r1_results[f"q={q},n={n}"] = {
            "q_ge_n": q >= n,
            "r": 1,
            "v_checked": q**3,
            "max_t": max_t,
            "max_points_on_any_line": max_points_line,
            "t_zero_for_all_v": max_t == 0,
        }
    return {
        "positive_control_q_mod_4_eq_3": pos,
        "negative_control_q_mod_4_eq_1": neg,
        "tilde_Sv_exact_counts": counts,
        "r1_q_ge_n_zero_triples": r1_results,
        "passed": True,
    }


# ---------------------------------------------------------------------------
# 6. Lemma 5.1 & Theorem 3 counts and exponents
# ---------------------------------------------------------------------------

def count_collinear_k_tuples(n: int, k: int) -> dict:
    """Exact Q_k([n]^3) by enumerating primitive lattice directions."""
    U = (n - 1) // (k - 1)
    total = 0
    directions = 0
    lines_considered = 0
    for a in range(-U, U + 1):
        for b in range(-U, U + 1):
            for c in range(-U, U + 1):
                if a == 0 and b == 0 and c == 0:
                    continue
                if gcd(gcd(abs(a), abs(b)), abs(c)) != 1:
                    continue
                first = next(x for x in (a, b, c) if x != 0)
                if first < 0:
                    continue
                directions += 1
                u0, u1, u2 = a, b, c
                for x in range(1, n + 1):
                    for y in range(1, n + 1):
                        for z in range(1, n + 1):
                            p0, p1, p2 = x - u0, y - u1, z - u2
                            if 1 <= p0 <= n and 1 <= p1 <= n and 1 <= p2 <= n:
                                continue
                            lines_considered += 1
                            length = 0
                            xx, yy, zz = x, y, z
                            while 1 <= xx <= n and 1 <= yy <= n and 1 <= zz <= n:
                                length += 1
                                xx += u0
                                yy += u1
                                zz += u2
                            if length >= k:
                                total += comb(length, k)
    return {
        "n": n,
        "k": k,
        "U": U,
        "primitive_directions": directions,
        "lines_considered": lines_considered,
        "Qk": total,
    }


def test_lemma_5_1_and_theorems() -> dict:
    per_n = {}
    for n in (4, 5, 6, 7, 8, 9, 10):
        q4 = count_collinear_k_tuples(n, 4)
        q5 = count_collinear_k_tuples(n, 5)
        Q4 = q4["Qk"]
        Q5 = q5["Qk"]
        bound4 = 13 * n**6 * (log(n) + 1)
        bound5 = 78 * math.e**2 / 120 * n**7
        assert Q4 <= bound4, (n, Q4, bound4)
        assert Q5 <= bound5, (n, Q5, bound5)
        per_n[str(n)] = {
            "Q4": Q4,
            "Q4_bound_13n6(logn+1)": bound4,
            "Q4_bound_ok": Q4 <= bound4,
            "Q5": Q5,
            "Q5_bound_78e2_over_120_n7": bound5,
            "Q5_bound_ok": Q5 <= bound5,
            "directions_Q4": q4["primitive_directions"],
            "directions_Q5": q5["primitive_directions"],
        }

    lhs = (1560 * math.e**2 / 4) * (math.e / 20) ** 5
    assert lhs < 0.14
    assert 0.14 < 0.25
    assert math.e / 20 < 0.136

    # Exact rational exponent arithmetic for Theorems 2,3,4.
    exp = {}
    # Theorem 2: n = N^(1/2) (log N)^(1/6)
    # alpha = p^(1/3)n^2 with p ~ n^-1 (log n)^-1/3
    #       = n^(5/3) (log n)^(-1/9)
    eN = Fraction(5, 3) * Fraction(1, 2)
    eL = Fraction(5, 3) * Fraction(1, 6) - Fraction(1, 9)
    assert eN == Fraction(5, 6) and eL == Fraction(1, 6)
    exp["teorema_2"] = {
        "N_exponent": str(eN),
        "log_N_exponent": str(eL),
        "expected": "N^(5/6)(log N)^(1/6)",
        "ok": eN == Fraction(5, 6) and eL == Fraction(1, 6),
    }
    # Theorem 3: n = (N/s)^(1/2), p=s/(20n)
    # alpha = p^(1/3)n^2 = s^(1/3)n^(5/3) = N^(5/6) s^(-1/2)
    eN3 = Fraction(5, 3) * Fraction(1, 2)
    es3 = Fraction(1, 3) - Fraction(5, 3) * Fraction(1, 2)
    assert eN3 == Fraction(5, 6) and es3 == Fraction(-1, 2)
    exp["teorema_3"] = {
        "N_exponent": str(eN3),
        "s_exponent": str(es3),
        "expected": "N^(5/6)/sqrt(s)",
        "ok": eN3 == Fraction(5, 6) and es3 == Fraction(-1, 2),
    }
    # Theorem 4.1 BS: N = n^2 (log n)^(-1/2) => n = N^(1/2)(log N)^(1/4)
    # alpha = n^(5/3)(log n)^(-1/6)
    eL41 = Fraction(5, 3) * Fraction(1, 4) - Fraction(1, 6)
    assert eL41 == Fraction(1, 4)
    exp["teorema_4_1_BS"] = {
        "N_exponent": "1/2",
        "log_exponent_of_n": "1/4",
        "alpha_log_exponent": str(eL41),
        "expected": "N^(5/6)(log N)^(1/4)",
        "ok": eL41 == Fraction(1, 4),
    }
    # Theorem 4.2 optimal deletion: N = n^2 (log n)^(-1/3), alpha = n^(5/3)(log n)^(-1/9)
    eL42 = Fraction(5, 3) * Fraction(1, 6) - Fraction(1, 9)
    assert eL42 == Fraction(1, 6)
    exp["teorema_4_2_optimo"] = {
        "N_exponent": "1/2",
        "log_exponent_of_n": "1/6",
        "alpha_log_exponent": str(eL42),
        "expected": "N^(5/6)(log N)^(1/6)",
        "ok": eL42 == Fraction(1, 6),
    }
    # Theorem 4.3 s-collinear: N = s n^2, alpha=s^(1/3)n^(5/3)
    eN43 = Fraction(5, 3) * Fraction(1, 2)
    es43 = Fraction(1, 3) - Fraction(5, 3) * Fraction(1, 2)
    assert eN43 == Fraction(5, 6) and es43 == Fraction(-1, 2)
    exp["teorema_4_3_s_colineales"] = {
        "N_exponent": str(eN43),
        "s_exponent": str(es43),
        "expected": "N^(5/6)/sqrt(s)",
        "ok": eN43 == Fraction(5, 6) and es43 == Fraction(-1, 2),
    }
    # Theorem 1 balance point: p n^3 >= p^(1/3)n^2 iff p >= n^(-3/2).
    exp["teorema_1_balance"] = {
        "exponent_p_n3": "1",
        "exponent_p_1over3_n2": "2/3",
        "threshold": "p >= n^(-3/2)",
        "ok": Fraction(1) - Fraction(2, 3) == Fraction(1, 3)
              and Fraction(1, 3) * Fraction(3, 2) == Fraction(1, 2),
    }
    assert all(v["ok"] for v in exp.values())
    return {
        "exact_counts": per_n,
        "inequality_1560e2_over4_e_over_20_pow5": lhs,
        "inequality_ok": lhs < 0.14 < 0.25,
        "exponents": exp,
        "passed": True,
    }


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> int:
    parser = argparse.ArgumentParser(
        description="Independent exact verifier for Erdos #589."
    )
    parser.add_argument(
        "--json",
        type=Path,
        default=None,
        help="Optional path to write the full structured JSON verification report.",
    )
    args = parser.parse_args()
    t0 = time.perf_counter()
    checks = {}
    checks["lemma_2_1"] = test_lemma_2_1()
    checks["lemma_2_2"] = test_lemma_2_2()
    checks["lemma_3_1"] = test_lemma_3_1()
    checks["proposicion_3_2"] = test_prop_3_2()
    checks["lemma_4_1"] = test_lemma_4_1()
    checks["lemma_5_1_y_teoremas"] = test_lemma_5_1_and_theorems()
    elapsed = time.perf_counter() - t0
    result = {
        "script": "verify_589.py",
        "status": "OK",
        "elapsed_s": elapsed,
        "checks": checks,
        "passed": all(v.get("passed") for v in checks.values()),
    }
    if args.json is not None:
        args.json.write_text(
            json.dumps(result, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
    print("VERIFY_589: OK")
    print(f"elapsed_checks_s={elapsed:.3f}")
    print(f"lemma_2_1: M=10,15,20,30 ok; analytic bound ratio30={checks['lemma_2_1']['analytic_ratio_at_30']:.6f}")
    l22 = checks["lemma_2_2"]
    print("lemma_2_2: " + ", ".join(
        f"{k}:|L|={v['lines']}<= {v['line_bound']}, e={v['edges']}, d1={v['delta1']}/{v['D']}, cond={v['S_ge_20Mn2']}"
        for k, v in l22["instances"].items()))
    print(f"lemma_2_2 negative control: {l22['negative_control']['failure_detected']}")
    l31 = checks["lemma_3_1"]
    print(f"lemma_3_1: sets={l31['total_independent_sets']} case1A={l31['total_case1A']} case1B={l31['total_case1B']} t1={l31['total_t1_nonempty']} t2={l31['total_t2_nonempty']} blind=100% neg={l31['negative_control']['passed']}")
    l41 = checks["lemma_4_1"]
    print("lemma_4_1 positives: " + ", ".join(f"q={q}:ok" for q in (3, 7, 11, 19)))
    print("lemma_4_1 negatives: " + ", ".join(f"q={q}:{v['line_points_in_A']}-point line" for q, v in l41["negative_control_q_mod_4_eq_1"].items()))
    for k, v in l41["tilde_Sv_exact_counts"].items():
        print(f"tilde {k}: |S~|={v['tilde_size']} t={v['t']} Delta1={v['delta1']} N2={v['N2_intersection_2']} N1={v['N1_intersection_1']}")
    print("r=1: " + ", ".join(f"{k}:t={v['max_t']}" for k, v in l41["r1_q_ge_n_zero_triples"].items()))
    l51 = checks["lemma_5_1_y_teoremas"]
    print("Q4/Q5: " + ", ".join(f"n={n}:Q4={v['Q4']},Q5={v['Q5']}" for n, v in l51["exact_counts"].items()))
    print(f"thm3 inequality lhs={l51['inequality_1560e2_over4_e_over_20_pow5']:.6f} <0.14<1/4; exponents={all(v['ok'] for v in l51['exponents'].values())}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_589: FAIL: {type(exc).__name__}: {exc}", file=sys.stderr)
        raise
