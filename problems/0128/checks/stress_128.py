#!/usr/bin/env python3
"""Deterministic exact stress checks for problem 0128 (no files, no subprocesses)."""

import json
from fractions import Fraction
from itertools import combinations_with_replacement, product


# ---------------------------------------------------------------------------
# Part 1: balanced subdivided C5 (a complete C5 blow-up with 200 atoms/class)
# ---------------------------------------------------------------------------

def run_part1():
    n = 1000
    class_size = 200
    weights = [1] * n
    original = [v // class_size for v in range(n)]
    relabeled = list(original)
    relabeled[0] = 2  # move mass 1/1000 from class 0 to class 2; edges unchanged

    missing = 0
    extra = 0
    for u in range(n):
        cu = original[u]
        lu = relabeled[u]
        for v in range(u + 1, n):
            cv = original[v]
            diff0 = (cu - cv) % 5
            is_edge = (diff0 == 1 or diff0 == 4)

            lv = relabeled[v]
            diff1 = abs(lu - lv)
            consecutive = (diff1 == 1 or diff1 == 4)

            if consecutive and not is_edge:
                missing += weights[u] * weights[v]
            elif is_edge and not consecutive:
                extra += weights[u] * weights[v]

    total = sum(weights)
    den = total * total
    m = Fraction(missing, den)
    b = Fraction(extra, den)
    threshold = Fraction(54, 1000)
    bound = threshold * m

    return {
        "construction": "balanced blow-up of C5: 5 classes x 200 atoms of mass 1/1000",
        "vertices": n,
        "class_size": class_size,
        "moved_mass": "1/1000",
        "relabeling": "one atom from class 0 to class 2; graph edges unchanged",
        "M_exact": str(m),
        "B_exact": str(b),
        "B_over_M_exact": str(b / m) if m else None,
        "threshold_factor": str(threshold),
        "threshold_times_M_exact": str(bound),
        "refutes_B_le_0.054_M": bool(b > bound),
    }


# ---------------------------------------------------------------------------
# Part 2: exhaustive integer check for five cyclic entries in [0, 18]
# ---------------------------------------------------------------------------

def cyclic_case(a):
    a0, a1, a2, a3, a4 = a
    neighbor_sums = (
        a4 + a1,
        a0 + a2,
        a1 + a3,
        a2 + a4,
        a3 + a0,
    )
    max_neighbor_sum = max(neighbor_sums)
    total = a0 + a1 + a2 + a3 + a4
    b = total - max_neighbor_sum
    adjacent_sum = a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a4 * a0
    lhs = b * b
    rhs = 2 * adjacent_sum
    return {
        "a": [a0, a1, a2, a3, a4],
        "sum_a": total,
        "neighbor_sums": list(neighbor_sums),
        "max_neighbor_sum": max_neighbor_sum,
        "b": b,
        "adjacent_sum": adjacent_sum,
        "lhs_b_squared": lhs,
        "rhs_2_adjacent_sum": rhs,
        "gap_lhs_minus_rhs": lhs - rhs,
        "ratio_lhs_over_rhs": None if rhs == 0 else str(Fraction(lhs, rhs)),
    }


def run_part2():
    lim = 19
    checked = 0
    counterexample_count = 0
    first_counterexample = None

    # Worst additive violation max(b^2 - 2*sum a_i a_{i+1}).
    worst_gap = -10**30
    worst_gap_tuple = None

    # Worst multiplicative value max(b^2 / (2*sum a_i a_{i+1})) for rhs > 0.
    ratio_num = -1
    ratio_den = 1
    ratio_tuple = None
    ratio_infinite = False
    ratio_inf_tuple = None

    for a0 in range(lim):
        for a1 in range(lim):
            sum01 = a0 + a1
            prod01 = a0 * a1
            for a2 in range(lim):
                sum012 = sum01 + a2
                prod012 = prod01 + a1 * a2
                m1 = a0 + a2
                for a3 in range(lim):
                    sum0123 = sum012 + a3
                    prod0123 = prod012 + a2 * a3
                    m2 = a1 + a3
                    m4 = a3 + a0
                    for a4 in range(lim):
                        total = sum0123 + a4
                        m0 = a4 + a1
                        m3 = a2 + a4

                        max_m = m0
                        if m1 > max_m:
                            max_m = m1
                        if m2 > max_m:
                            max_m = m2
                        if m3 > max_m:
                            max_m = m3
                        if m4 > max_m:
                            max_m = m4

                        b = total - max_m
                        lhs = b * b
                        adjacent_sum = prod0123 + a3 * a4 + a4 * a0
                        rhs = 2 * adjacent_sum
                        gap = lhs - rhs

                        checked += 1
                        if gap > worst_gap:
                            worst_gap = gap
                            worst_gap_tuple = (a0, a1, a2, a3, a4)

                        if gap > 0:
                            counterexample_count += 1
                            if first_counterexample is None:
                                first_counterexample = (a0, a1, a2, a3, a4)

                        if rhs == 0:
                            if lhs > 0 and not ratio_infinite:
                                ratio_infinite = True
                                ratio_inf_tuple = (a0, a1, a2, a3, a4)
                        elif not ratio_infinite:
                            if ratio_num < 0 or lhs * ratio_den > ratio_num * rhs:
                                ratio_num = lhs
                                ratio_den = rhs
                                ratio_tuple = (a0, a1, a2, a3, a4)

    if worst_gap_tuple is None:
        worst_gap_case = None
    else:
        worst_gap_case = cyclic_case(worst_gap_tuple)

    if ratio_infinite:
        worst_ratio = {
            "a": list(ratio_inf_tuple),
            "ratio": "infinity",
            "lhs_b_squared": cyclic_case(ratio_inf_tuple)["lhs_b_squared"],
            "rhs_2_adjacent_sum": 0,
        }
    elif ratio_tuple is None:
        worst_ratio = None
    else:
        worst_ratio = cyclic_case(ratio_tuple)

    if first_counterexample is None:
        first_ce = None
    else:
        first_ce = cyclic_case(first_counterexample)

    return {
        "domain": "five cyclic integers a_i in [0,18]",
        "tuples_checked": checked,
        "expected_tuples": lim ** 5,
        "inequality": "b^2 <= 2*sum_i a_i*a_{i+1}, b=sum(a)-max_i(a_{i-1}+a_{i+1})",
        "holds": bool(counterexample_count == 0),
        "counterexample_count": counterexample_count,
        "first_counterexample_lex": first_ce,
        "worst_case_by_ratio": worst_ratio,
        "worst_case_by_gap": worst_gap_case,
        "max_gap_lhs_minus_rhs": worst_gap,
    }


# ---------------------------------------------------------------------------
# Part 3: reassignment stress on C5 plus 1..3 small extra weighted vertices
# ---------------------------------------------------------------------------

TOTAL3 = 10000
DEN3 = TOTAL3 * TOTAL3
M3_LIMIT_INT = 10000  # 0.0001 after division by TOTAL3^2

TARGETS3 = (
    (2000, 2000, 2000, 2000, 2000),
    (2100, 1900, 2000, 2000, 2000),
    (1900, 2100, 1900, 2100, 2000),
)
WEIGHT_LADDER = (1, 2, 3, 5, 10, 50)
K3_WEIGHT_LADDER = (1, 3, 5, 10, 50)

CONSECUTIVE = tuple(
    tuple(abs(i - j) in (1, 4) for j in range(5))
    for i in range(5)
)
ADJ_LABEL_PAIR = tuple(((q - 1) % 5, (q + 1) % 5) for q in range(5))


def independent_mask(mask):
    for i in range(5):
        if ((mask >> i) & 1) and ((mask >> ((i + 1) % 5)) & 1):
            return False
    return True


INDEPENDENT_MASKS = tuple(m for m in range(32) if independent_mask(m))
MASK_BASE_BITS = {
    mask: tuple(q for q in range(5) if (mask >> q) & 1)
    for mask in INDEPENDENT_MASKS
}

BASE_ADJ5 = (
    (1 << 1) | (1 << 4),
    (1 << 0) | (1 << 2),
    (1 << 1) | (1 << 3),
    (1 << 2) | (1 << 4),
    (1 << 3) | (1 << 0),
)


def normalized_string(integer_numerator):
    return str(Fraction(integer_numerator, DEN3))


def class_metrics(weights, labels, adj):
    n = len(weights)
    missing = 0
    extra = 0
    for u in range(n):
        lu = labels[u]
        wu = weights[u]
        bits = adj[u]
        for v in range(u + 1, n):
            prod = wu * weights[v]
            is_edge = ((bits >> v) & 1) != 0
            consecutive = CONSECUTIVE[lu][labels[v]]
            if consecutive:
                if not is_edge:
                    missing += prod
            elif is_edge:
                extra += prod
    return missing, extra


def reassign_and_metrics(weights, labels, adj):
    n = len(weights)
    new_labels = []
    for v in range(n):
        scores = [0, 0, 0, 0, 0]
        bits = adj[v]
        while bits:
            low = bits & -bits
            u = low.bit_length() - 1
            bits ^= low
            q = labels[u]
            wu = weights[u]
            j1, j2 = ADJ_LABEL_PAIR[q]
            scores[j1] += wu
            scores[j2] += wu
        best = 0
        best_score = scores[0]
        for j in range(1, 5):
            if scores[j] > best_score:
                best_score = scores[j]
                best = j
        new_labels.append(best)

    missing = 0
    extra = 0
    for u in range(n):
        lu = new_labels[u]
        wu = weights[u]
        bits = adj[u]
        for v in range(u + 1, n):
            prod = wu * weights[v]
            is_edge = ((bits >> v) & 1) != 0
            consecutive = CONSECUTIVE[lu][new_labels[v]]
            if consecutive:
                if not is_edge:
                    missing += prod
            elif is_edge:
                extra += prod
    return new_labels, missing, extra


def make_adj(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def count_triangles(adj, n):
    count = 0
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                common = adj[u] & adj[v]
                common &= ~((1 << (v + 1)) - 1)
                while common:
                    count += 1
                    common &= common - 1
    return count


def edge_string(adj, n):
    return ",".join(
        "%d-%d" % (u, v)
        for u in range(n)
        for v in range(u + 1, n)
        if (adj[u] >> v) & 1
    )


def run_part3():
    stats = {
        "instances_evaluated": 0,
        "valid_by_extra_count": {"1": 0, "2": 0, "3": 0},
        "violations_B_prime_gt_M_prime_over_11": 0,
        "max_initial_M_int": 0,
        "max_initial_B_int": 0,
    }

    best = {
        "max_M_prime_int": 0,
        "max_M_prime_witness": None,
        "max_B_prime_int": 0,
        "max_B_prime_witness": None,
        "max_ratio_num": 0,
        "max_ratio_den": 1,
        "max_ratio_infinite": False,
        "max_ratio_witness": None,
        "max_margin": None,
        "max_margin_witness": None,
    }

    def witness(init_m, init_b, weights, labels, adj, new_labels, mp, bp):
        return {
            "weights": list(weights),
            "initial_labels": list(labels),
            "reassigned_labels": list(new_labels),
            "edges": edge_string(adj, len(weights)),
            "M_initial_int": init_m,
            "B_initial_int": init_b,
            "M_prime_int": mp,
            "B_prime_int": bp,
        }

    def record(init_m, init_b, weights, labels, adj, new_labels, mp, bp):
        k = len(weights) - 5
        stats["instances_evaluated"] += 1
        stats["valid_by_extra_count"][str(k)] += 1

        if init_m > stats["max_initial_M_int"]:
            stats["max_initial_M_int"] = init_m
        if init_b > stats["max_initial_B_int"]:
            stats["max_initial_B_int"] = init_b

        if mp > best["max_M_prime_int"]:
            best["max_M_prime_int"] = mp
            best["max_M_prime_witness"] = witness(
                init_m, init_b, weights, labels, adj, new_labels, mp, bp
            )

        if bp > best["max_B_prime_int"]:
            best["max_B_prime_int"] = bp
            best["max_B_prime_witness"] = witness(
                init_m, init_b, weights, labels, adj, new_labels, mp, bp
            )

        margin = 11 * bp - mp
        if margin > 0:
            stats["violations_B_prime_gt_M_prime_over_11"] += 1
        if best["max_margin"] is None or margin > best["max_margin"]:
            best["max_margin"] = margin
            best["max_margin_witness"] = witness(
                init_m, init_b, weights, labels, adj, new_labels, mp, bp
            )

        if mp == 0:
            if bp > 0 and not best["max_ratio_infinite"]:
                best["max_ratio_infinite"] = True
                best["max_ratio_num"] = 1
                best["max_ratio_den"] = 0
                best["max_ratio_witness"] = witness(
                    init_m, init_b, weights, labels, adj, new_labels, mp, bp
                )
        elif not best["max_ratio_infinite"]:
            if (
                best["max_ratio_witness"] is None
                or bp * best["max_ratio_den"] > best["max_ratio_num"] * mp
            ):
                best["max_ratio_num"] = bp
                best["max_ratio_den"] = mp
                best["max_ratio_witness"] = witness(
                    init_m, init_b, weights, labels, adj, new_labels, mp, bp
                )

    def evaluate_family(k, weight_tuples, target_tuples):
        label_choices = tuple(product(range(5), repeat=k))

        for targets in target_tuples:
            for ws in weight_tuples:
                for cs in label_choices:
                    extra_in_class = [0, 0, 0, 0, 0]
                    for r in range(k):
                        extra_in_class[cs[r]] += ws[r]
                    base_weights = [
                        targets[q] - extra_in_class[q] for q in range(5)
                    ]
                    if min(base_weights) <= 0:
                        continue

                    allowed = []
                    feasible = True
                    for r in range(k):
                        e = ws[r]
                        c = cs[r]
                        req0 = (c - 1) % 5
                        req1 = (c + 1) % 5
                        opts = []
                        for mask in INDEPENDENT_MASKS:
                            miss = 0
                            outer = 0
                            if not ((mask >> req0) & 1):
                                miss += e * base_weights[req0]
                            if not ((mask >> req1) & 1):
                                miss += e * base_weights[req1]
                            for q in MASK_BASE_BITS[mask]:
                                if q != req0 and q != req1:
                                    outer += e * base_weights[q]
                            if miss <= M3_LIMIT_INT:
                                opts.append((mask, miss, outer))
                        if not opts:
                            feasible = False
                            break
                        allowed.append(opts)
                    if not feasible:
                        continue

                    full_weights = tuple(base_weights) + tuple(ws)
                    full_labels = (0, 1, 2, 3, 4) + tuple(cs)
                    n = 5 + k

                    for choice in product(*allowed):
                        masks = tuple(item[0] for item in choice)
                        m0 = sum(item[1] for item in choice)
                        b0 = sum(item[2] for item in choice)
                        if m0 > M3_LIMIT_INT:
                            continue

                        adj0 = list(BASE_ADJ5) + [0] * k
                        for r in range(k):
                            vr = 5 + r
                            for q in MASK_BASE_BITS[masks[r]]:
                                adj0[vr] |= 1 << q
                                adj0[q] |= 1 << vr

                        pairs = []
                        for r in range(k):
                            for s in range(r + 1, k):
                                cr = cs[r]
                                csx = cs[s]
                                pairs.append((
                                    r,
                                    s,
                                    ws[r] * ws[s],
                                    CONSECUTIVE[cr][csx],
                                    (masks[r] & masks[s]) == 0,
                                ))

                        for edge_code in range(1 << len(pairs)):
                            if k == 3 and edge_code == 7:
                                continue  # triangle on the three extra vertices
                            ok = True
                            add_m = 0
                            add_b = 0
                            for pid, (_, _, prod, cons, compatible) in enumerate(pairs):
                                present = ((edge_code >> pid) & 1) != 0
                                if present:
                                    if not compatible:
                                        ok = False
                                        break
                                    if not cons:
                                        add_b += prod
                                elif cons:
                                    add_m += prod
                            if not ok:
                                continue

                            init_m = m0 + add_m
                            init_b = b0 + add_b
                            if init_m <= 0 or init_b <= 0:
                                continue
                            if init_m > M3_LIMIT_INT:
                                continue

                            adj = list(adj0)
                            for pid, (r, s, _, _, _) in enumerate(pairs):
                                if (edge_code >> pid) & 1:
                                    vr = 5 + r
                                    vs = 5 + s
                                    adj[vr] |= 1 << vs
                                    adj[vs] |= 1 << vr

                            new_labels, mp, bp = reassign_and_metrics(
                                full_weights, full_labels, adj
                            )
                            record(
                                init_m, init_b, full_weights, full_labels,
                                adj, new_labels, mp, bp
                            )

    for k in (1, 2, 3):
        ladder = WEIGHT_LADDER if k < 3 else K3_WEIGHT_LADDER
        weight_tuples = tuple(combinations_with_replacement(ladder, k))
        target_tuples = TARGETS3 if k < 3 else TARGETS3[:2]
        evaluate_family(k, weight_tuples, target_tuples)

    if best["max_ratio_infinite"]:
        max_ratio_exact = "infinity"
    else:
        max_ratio_exact = str(Fraction(best["max_ratio_num"], best["max_ratio_den"]))

    # Sanity controls: plain weighted C5, and a triangle (invalid density).
    cycle_edges = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0))
    cycle_weights = (2000, 2000, 2000, 2000, 2000)
    cycle_labels = (0, 1, 2, 3, 4)
    cycle_adj = make_adj(5, cycle_edges)
    cycle_m0, cycle_b0 = class_metrics(cycle_weights, cycle_labels, cycle_adj)
    cycle_new, cycle_mp, cycle_bp = reassign_and_metrics(
        cycle_weights, cycle_labels, cycle_adj
    )
    cycle_tri = count_triangles(cycle_adj, 5)

    triangle_edges = ((0, 1), (0, 2), (1, 2))
    triangle_weights = (3334, 3333, 3333)
    triangle_labels = (0, 1, 2)
    triangle_adj = make_adj(3, triangle_edges)
    tri_m0, tri_b0 = class_metrics(
        triangle_weights, triangle_labels, triangle_adj
    )
    tri_new, tri_mp, tri_bp = reassign_and_metrics(
        triangle_weights, triangle_labels, triangle_adj
    )
    tri_count = count_triangles(triangle_adj, 3)

    controls = {
        "cycle_negative_control": {
            "role": "triangle-free and no violation",
            "weights": list(cycle_weights),
            "initial_labels": list(cycle_labels),
            "reassigned_labels": cycle_new,
            "M_initial_int": cycle_m0,
            "B_initial_int": cycle_b0,
            "M_prime_int": cycle_mp,
            "B_prime_int": cycle_bp,
            "triangle_count": cycle_tri,
            "triangle_free": bool(cycle_tri == 0),
            "violates_B_prime_gt_M_prime_over_11": bool(11 * cycle_bp > cycle_mp),
        },
        "triangle_positive_control": {
            "role": "detected triangle and violation control (outside triangle-free domain)",
            "weights": list(triangle_weights),
            "initial_labels": list(triangle_labels),
            "reassigned_labels": tri_new,
            "M_initial_int": tri_m0,
            "B_initial_int": tri_b0,
            "M_prime_int": tri_mp,
            "B_prime_int": tri_bp,
            "triangle_count": tri_count,
            "triangle_free": bool(tri_count == 0),
            "violates_B_prime_gt_M_prime_over_11": bool(11 * tri_bp > tri_mp),
        },
    }

    return {
        "model": {
            "total_weight": TOTAL3,
            "normalization_denominator": DEN3,
            "M_limit": "1/10000 = 0.0001",
            "initial_class_weight_range": "[0.19, 0.21]",
            "extra_count_range": [1, 3],
            "extra_weight_ladder_k1_k2": list(WEIGHT_LADDER),
            "extra_weight_ladder_k3": list(K3_WEIGHT_LADDER),
            "target_class_totals_k1_k2": [list(t) for t in TARGETS3],
            "target_class_totals_k3": [list(t) for t in TARGETS3[:2]],
            "initial_requirements": "triangle-free, absent consecutive pairs M>0, outer edges B>0, M<=0.0001",
            "reassignment": "simultaneous; maximize neighbor weight in initial adjacent classes; lower label wins ties",
        },
        "counts": stats,
        "max_initial_M_normalized": normalized_string(stats["max_initial_M_int"]),
        "max_initial_B_normalized": normalized_string(stats["max_initial_B_int"]),
        "max_M_prime_int": best["max_M_prime_int"],
        "max_M_prime_normalized": normalized_string(best["max_M_prime_int"]),
        "max_M_prime_witness": best["max_M_prime_witness"],
        "max_B_prime_int": best["max_B_prime_int"],
        "max_B_prime_normalized": normalized_string(best["max_B_prime_int"]),
        "max_B_prime_witness": best["max_B_prime_witness"],
        "max_B_prime_over_M_prime_exact": max_ratio_exact,
        "max_B_prime_over_M_prime_witness": best["max_ratio_witness"],
        "max_margin_11B_prime_minus_M_prime_int": best["max_margin"],
        "max_margin_witness": best["max_margin_witness"],
        "found_counterexample_B_prime_gt_M_prime_over_11": bool(
            stats["violations_B_prime_gt_M_prime_over_11"] > 0
        ),
        "controls": controls,
    }


def main():
    result = {
        "part1": run_part1(),
        "part2": run_part2(),
        "part3": run_part3(),
    }
    text = json.dumps(result, sort_keys=True, separators=(",", ":"))
    if len(text.encode("utf-8")) > 10240:
        # Keep the contract even if adding diagnostic fields in the future.
        result["part3"].pop("max_M_prime_witness", None)
        result["part3"].pop("max_B_prime_witness", None)
        result["part3"].pop("max_margin_witness", None)
        text = json.dumps(result, sort_keys=True, separators=(",", ":"))
    print(text)


if __name__ == "__main__":
    main()
