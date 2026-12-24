#!/usr/bin/env python3
"""Independent exact verifier for Erdős #1178: f_3(n, 10, 7) <= (10/111)n^2 + O(n).

Standard library only; no network, no subprocesses, no file writes, no floats.
Prints a structured JSON verification report to stdout and exits 0 iff all checks pass.
"""
from __future__ import annotations

import itertools
import json
import sys
from collections import Counter, deque
from fractions import Fraction as F

ROOT_BASE = (0, 1, 2)
DOUBLE_CANONICAL = frozenset({
    (0, 1, 2),
    (0, 3, 4),
    (1, 3, 5),
    (1, 3, 6),
    (1, 4, 7),
    (1, 4, 8),
})


# ---------------------------------------------------------------------------
# 1. Exact rational arithmetic checks
# ---------------------------------------------------------------------------

def check_discharging_arithmetic():
    b7_new = F(30, 333)
    b7_old = F(13, 144)
    gap = b7_old - b7_new
    min_deg_loss = F(1, 12)
    double_coeff = (F(4, 5) - F(1, 6)) / 4  # 19/120

    tree_bal = {s: 30 * s - 37 * (s - 1) for s in range(1, 7)}
    u1_min = tree_bal[6] + 5 * tree_bal[5]
    u2_min = 2 * tree_bal[6] + 4 * tree_bal[5]
    u3_min = 3 * tree_bal[6] + 3 * tree_bal[4]
    size4_bonus = tree_bal[4] - tree_bal[5]

    checks = {
        "b7_eq_10_111": b7_new == F(10, 111),
        "strict_improvement_gap_1_5328": gap == F(1, 5328) and gap > 0,
        "min_deg_loss_lt_b7": min_deg_loss < b7_new,
        "tree_balances_exact": tree_bal == {1: 30, 2: 23, 3: 16, 4: 9, 5: 2, 6: -5},
        "family_min_balances_exact": (u1_min, u2_min, u3_min) == (5, -2, 12),
        "size4_bonus_eq_7": size4_bonus == 7,
        "prism_reserve_le_30": 3 * 2 <= tree_bal[1],
        "double_coeff_eq_19_120_lt_1_6": double_coeff == F(19, 120) and double_coeff < F(1, 6),
        "unloaded_trees_pay_half_per_edge": all(tree_bal[s] >= F(s - 1, 2) for s in range(2, 6)),
        "u12_marked_families_pay_half": all(-2 + 7 * j >= 2 * j for j in range(1, 5)),
        "u3_marked_families_pay_half": u3_min >= F(9, 2),
    }
    return {
        "b7_new": str(b7_new),
        "b7_old": str(b7_old),
        "gap": str(gap),
        "double_coeff": str(double_coeff),
        "checks": checks,
        "ok": all(checks.values()),
    }


# ---------------------------------------------------------------------------
# 2. Canonical enumeration of all 6-vertex trees (Prufer) and 1,458 families
# ---------------------------------------------------------------------------

def tree_from_prufer(code):
    n = len(code) + 2
    deg = [1] * n
    for x in code:
        deg[x] += 1
    edges = []
    for x in code:
        leaf = next(i for i in range(n) if deg[i] == 1)
        edges.append((min(leaf, x), max(leaf, x)))
        deg[leaf] -= 1
        deg[x] -= 1
    u, v = [i for i in range(n) if deg[i] == 1]
    edges.append((min(u, v), max(u, v)))
    return tuple(sorted(edges))


def canonical_tree(edges):
    best = None
    for perm in itertools.permutations(range(6)):
        mapped = tuple(sorted((min(perm[u], perm[v]), max(perm[u], perm[v])) for u, v in edges))
        if best is None or mapped < best:
            best = mapped
    return best


def generate_canonical_trees():
    seen = {}
    for code in itertools.product(range(6), repeat=4):
        edges = tree_from_prufer(code)
        canon = canonical_tree(edges)
        seen[canon] = seen.get(canon, 0) + 1
    return sorted(seen.items())  # list of (canon_edges, labeled_count)


# ---------------------------------------------------------------------------
# 3. Projection multigraph P_f, components, full roots, Branch (i) & (ii)
# ---------------------------------------------------------------------------

def projection_edges(family, root):
    rset = set(root)
    edges = []
    for h in family:
        if h == root:
            continue
        inter = rset.intersection(h)
        if len(inter) == 1:
            rem = tuple(sorted(set(h) - rset))
            edges.append((rem, h))
    return edges


def components_of_projection(family, root):
    ext = [v for v in range(9) if v not in root]
    edges = projection_edges(family, root)
    adj = {v: [] for v in ext}
    for (u, v), h in edges:
        adj[u].append((v, h))
        adj[v].append((u, h))
    visited = set()
    comps = []
    for v in ext:
        if v in visited:
            continue
        q = deque([v])
        visited.add(v)
        verts = []
        edge_count = 0
        triples = set()
        while q:
            cur = q.popleft()
            verts.append(cur)
            for nb, h in adj[cur]:
                edge_count += 1
                triples.add(h)
                if nb not in visited:
                    visited.add(nb)
                    q.append(nb)
        edge_count //= 2
        is_tree = (edge_count == len(verts) - 1)
        comps.append({
            "verts": tuple(sorted(verts)),
            "edge_count": edge_count,
            "is_tree": is_tree,
            "triples": frozenset(triples),
        })
    return comps


def is_full_root(family, root):
    comps = components_of_projection(family, root)
    return len(comps) == 1 and comps[0]["is_tree"] and len(comps[0]["verts"]) == 6


def loaded_component(family, root, full_root):
    edge_verts = set(full_root) - set(root)
    assert len(edge_verts) == 2
    for comp in components_of_projection(family, root):
        if edge_verts.issubset(comp["verts"]):
            return comp
    raise AssertionError("full_root edge missing from projection")


def find_branch_i_witness(family, full_roots, non_full_roots):
    for f in non_full_roots:
        comps = components_of_projection(family, f)
        isolated = [c["verts"][0] for c in comps if len(c["verts"]) == 1]
        if not isolated:
            continue
        loaded_sets = {loaded_component(family, f, e)["verts"] for e in full_roots}
        if len(loaded_sets) != 1:
            continue
        comp_verts = next(iter(loaded_sets))
        # Search for 3 triples in family forming a loose triangle with:
        # - tips = {x} union P where x in isolated, P subset f (|P| = 2)
        # - 3 interior vertices all in comp_verts
        for x in isolated:
            for P in itertools.combinations(f, 2):
                tips = (P[0], P[1], x)
                for T in itertools.combinations(family, 3):
                    if f in T:
                        continue
                    vcounts = Counter(v for tri in T for v in tri)
                    if len(vcounts) != 6:
                        continue
                    deg1 = tuple(sorted(v for v, c in vcounts.items() if c == 1))
                    deg2 = tuple(sorted(v for v, c in vcounts.items() if c == 2))
                    if len(deg1) != 3 or len(deg2) != 3:
                        continue
                    if set(deg1) != set(tips):
                        continue
                    if not set(deg2).issubset(comp_verts):
                        continue
                    # Each pair of triples in T must intersect in 1 vertex
                    if all(len(set(a) & set(b)) == 1 for a, b in itertools.combinations(T, 2)):
                        return {
                            "f": list(f),
                            "x": x,
                            "tips": list(deg1),
                            "interiors": list(deg2),
                            "triples": [list(t) for t in T],
                            "loaded_verts": list(comp_verts),
                        }
    return None


def verify_branch_i_witness(family, full_roots, witness):
    f = tuple(witness["f"])
    if f not in family or f in full_roots:
        return False, "invalid non-full root f"
    x = witness["x"]
    comps = components_of_projection(family, f)
    if not any(len(c["verts"]) == 1 and c["verts"][0] == x for c in comps):
        return False, "x is not isolated in P_f"
    loaded_verts = set(loaded_component(family, f, full_roots[0])["verts"])
    triples = [tuple(t) for t in witness["triples"]]
    if len(set(triples)) != 3 or any(t not in family or t == f for t in triples):
        return False, "invalid triangle triples"
    if not all(len(set(a) & set(b)) == 1 for a, b in itertools.combinations(triples, 2)):
        return False, "not a loose triangle"
    vcounts = Counter(v for t in triples for v in t)
    deg1 = sorted(v for v, c in vcounts.items() if c == 1)
    deg2 = sorted(v for v, c in vcounts.items() if c == 2)
    if deg1 != sorted(witness["tips"]) or deg2 != sorted(witness["interiors"]):
        return False, "tips or interiors mismatch"
    if len(set(deg1) & set(f)) != 2 or x not in deg1:
        return False, "tips do not match {x} union pair in f"
    if not set(deg2).issubset(loaded_verts):
        return False, "interiors not in loaded tree"
    return True, "ok"


def find_branch_ii_iso(family):
    fset = frozenset(family)
    # Match two full roots to (0,1,2) and (0,3,4) to prune 9! down to tiny search
    full_roots = [e for e in family if is_full_root(family, e)]
    if len(full_roots) != 2:
        return None
    r1, r2 = full_roots
    inter = set(r1) & set(r2)
    if len(inter) != 1:
        return None
    o = next(iter(inter))
    rem1 = [v for v in r1 if v != o]
    rem2 = [v for v in r2 if v != o]
    others = [v for v in range(9) if v not in r1 and v not in r2]
    for a1, a2 in [(rem1, rem2), (rem2, rem1)]:
        for p1 in itertools.permutations(a1):
            for p2 in itertools.permutations(a2):
                for p3 in itertools.permutations(others):
                    # mapping canonical -> family
                    img = [o, p1[0], p1[1], p2[0], p2[1], p3[0], p3[1], p3[2], p3[3]]
                    mapped = frozenset(tuple(sorted((img[a], img[b], img[c]))) for a, b, c in DOUBLE_CANONICAL)
                    if mapped == fset:
                        return img
    return None


def verify_branch_ii_iso(family, img):
    if len(img) != 9 or set(img) != set(range(9)):
        return False
    mapped = frozenset(tuple(sorted((img[a], img[b], img[c]))) for a, b, c in DOUBLE_CANONICAL)
    return mapped == frozenset(family)


def verify_double_private_points(family, non_full_roots):
    pair_counts = Counter()
    v_counts = Counter()
    for t in family:
        for v in t:
            v_counts[v] += 1
        for p in itertools.combinations(t, 2):
            pair_counts[p] += 1
    for f in non_full_roots:
        rep_pairs = [p for p in itertools.combinations(f, 2) if pair_counts[p] > 1]
        if len(rep_pairs) != 1 or pair_counts[rep_pairs[0]] != 2:
            return False
        priv = (set(f) - set(rep_pairs[0])).pop()
        if v_counts[priv] != 1:
            return False
    return True


# ---------------------------------------------------------------------------
# 4. Full exhaustive run + twin-implication + weighted labeled count + mutants
# ---------------------------------------------------------------------------

def main() -> int:
    arith = check_discharging_arithmetic()
    canon_trees = generate_canonical_trees()
    assert len(canon_trees) == 6
    assert sum(cnt for _, cnt in canon_trees) == 1296

    u_dist = Counter()
    u3_sizes = Counter()
    u2_total = 0
    u2_critical = 0
    branch_i_count = 0
    branch_ii_count = 0
    branch_both = 0
    branch_neither = 0
    cyclic_failures = 0
    double_private_ok = 0

    labeled_total = 0
    labeled_prism = 0
    labeled_double = 0

    twin_pairs = 0
    twin_triggers = 0
    twin_conclusion_checks = 0
    twin_failures = 0
    twin_g_full_failures = 0

    pos_i_sample = None
    pos_ii_sample = None

    for canon_edges, tree_weight in canon_trees:
        for colors in itertools.product((0, 1, 2), repeat=5):
            # Vertices 3..8 correspond to tree vertices 0..5
            triples = [ROOT_BASE]
            for (u, v), col in zip(canon_edges, colors):
                triples.append(tuple(sorted((col, u + 3, v + 3))))
            family = tuple(sorted(triples))
            assert len(set(family)) == 6
            labeled_total += tree_weight

            full_roots = [e for e in family if is_full_root(family, e)]
            non_full_roots = [e for e in family if e not in full_roots]
            u = len(full_roots)
            u_dist[u] += 1
            assert 1 <= u <= 3

            # Verify no cyclic loaded components
            for f in non_full_roots:
                for e in full_roots:
                    comp = loaded_component(family, f, e)
                    if not comp["is_tree"]:
                        cyclic_failures += 1

            # u = 3 check: all loaded components have size exactly 4
            if u == 3:
                for f in non_full_roots:
                    for e in full_roots:
                        u3_sizes[len(loaded_component(family, f, e)["verts"])] += 1

            # u = 2 classification
            if u == 2:
                u2_total += 1
                loaded_sizes = []
                for f in non_full_roots:
                    sizes_f = {len(loaded_component(family, f, e)["verts"]) for e in full_roots}
                    assert len(sizes_f) == 1
                    loaded_sizes.append(next(iter(sizes_f)))
                if all(s == 5 for s in loaded_sizes):
                    u2_critical += 1
                    wit_i = find_branch_i_witness(family, full_roots, non_full_roots)
                    iso_ii = find_branch_ii_iso(family)
                    has_i = wit_i is not None
                    has_ii = iso_ii is not None
                    if has_i and has_ii:
                        branch_both += 1
                    elif has_i:
                        branch_i_count += 1
                        labeled_prism += tree_weight
                        ok_w, _ = verify_branch_i_witness(family, full_roots, wit_i)
                        assert ok_w
                        if pos_i_sample is None:
                            pos_i_sample = (family, full_roots, wit_i)
                    elif has_ii:
                        branch_ii_count += 1
                        labeled_double += tree_weight
                        assert verify_branch_ii_iso(family, iso_ii)
                        if verify_double_private_points(family, non_full_roots):
                            double_private_ok += 1
                        if pos_ii_sample is None:
                            pos_ii_sample = (family, full_roots, iso_ii)
                    else:
                        branch_neither += 1

            # Twin-root implication check (Section 4.2)
            for f in family:
                for g in family:
                    if f == g:
                        continue
                    if len(set(f) & set(g)) != 2:
                        continue
                    twin_pairs += 1
                    priv_a = (set(f) - set(g)).pop()
                    priv_b = (set(g) - set(f)).pop()
                    if g in full_roots:
                        twin_g_full_failures += 1
                    # Check across every choice of full root e_f for f and e_g for g
                    if f in full_roots:
                        continue
                    for e_f in full_roots:
                        comp_f = loaded_component(family, f, e_f)
                        if any(priv_a in h and priv_b not in h for h in comp_f["triples"]):
                            twin_triggers += 1
                            for e_g in full_roots:
                                comp_g = loaded_component(family, g, e_g)
                                twin_conclusion_checks += 1
                                if len(comp_g["verts"]) > 4:
                                    twin_failures += 1

    # Adversarial mutation controls
    fam_i, full_i, wit_i = pos_i_sample
    fam_ii, full_ii, iso_ii = pos_ii_sample

    # M1: verify Branch (i) witness fails on Branch (ii) family
    m1_ok = not verify_branch_i_witness(fam_ii, full_ii, wit_i)[0]
    # M2: corrupt one tip in Branch (i) witness
    bad_wit = dict(wit_i)
    bad_tips = list(wit_i["tips"])
    bad_tips[0] = (bad_tips[0] + 1) % 9
    if bad_tips[0] in bad_tips[1:]:
        bad_tips[0] = next(v for v in range(9) if v not in wit_i["tips"])
    bad_wit["tips"] = bad_tips
    m2_ok = not verify_branch_i_witness(fam_i, full_i, bad_wit)[0]
    # M3: swap two vertices in Branch (ii) isomorphism (0 and 5)
    bad_iso = list(iso_ii)
    bad_iso[0], bad_iso[5] = bad_iso[5], bad_iso[0]
    m3_ok = not verify_branch_ii_iso(fam_ii, bad_iso)

    exhaustive_ok = (
        sum(u_dist.values()) == 1458
        and dict(u_dist) == {1: 930, 2: 408, 3: 120}
        and cyclic_failures == 0
        and dict(u3_sizes) == {4: 1080}
        and u2_total == 408
        and u2_critical == 126
        and branch_i_count == 30
        and branch_ii_count == 96
        and branch_both == 0
        and branch_neither == 0
        and double_private_ok == 96
        and labeled_total == 314928
        and labeled_prism == 3240
        and labeled_double == 1080
    )
    twin_ok = (
        twin_g_full_failures == 0
        and twin_failures == 0
        and twin_conclusion_checks == 2184
    )
    mut_ok = m1_ok and m2_ok and m3_ok
    all_ok = arith["ok"] and exhaustive_ok and twin_ok and mut_ok

    report = {
        "problem": "Erdos #1178",
        "result": "f_3(n, 10, 7) <= (10/111)n^2 + O(n) for all simple 3-graphs",
        "arithmetic": arith,
        "exhaustive_canonical": {
            "unlabeled_6_vertex_trees": len(canon_trees),
            "canonical_presentations_checked": sum(u_dist.values()),
            "u_distribution": {str(k): v for k, v in sorted(u_dist.items())},
            "u3_loaded_tree_sizes": {str(k): v for k, v in sorted(u3_sizes.items())},
            "u2_total": u2_total,
            "u2_critical": u2_critical,
            "branch_i_prism": branch_i_count,
            "branch_ii_double": branch_ii_count,
            "branch_both": branch_both,
            "branch_neither": branch_neither,
            "double_private_points_ok": double_private_ok,
            "labeled_total_by_orbit_weights": labeled_total,
            "labeled_prism_by_orbit_weights": labeled_prism,
            "labeled_double_by_orbit_weights": labeled_double,
            "ok": exhaustive_ok,
        },
        "twin_implication": {
            "twin_pairs_checked": twin_pairs,
            "triggers": twin_triggers,
            "conclusion_checks": twin_conclusion_checks,
            "g_full_failures": twin_g_full_failures,
            "size_gt_4_failures": twin_failures,
            "ok": twin_ok,
        },
        "mutations": {
            "M1_branch_i_witness_on_double_rejected": m1_ok,
            "M2_corrupted_tip_rejected": m2_ok,
            "M3_swapped_double_iso_rejected": m3_ok,
            "ok": mut_ok,
        },
        "all_ok": all_ok,
    }
    print(json.dumps(report, indent=2))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
