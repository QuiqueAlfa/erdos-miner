#!/usr/bin/env python3
"""Blind verifier for the mathematical certificate (ASCII, stdlib only).

A) Z5 fillings: integer slots at i-1 and i+1, one partial slot at i+2*sign
   (sign in {-1,+1}), all other slots zero.  Pair products (including
   squares) are counted across the two signs for every center i.
B) Exact enumeration of integer quintuples (x,p,y,q,r) in 0..10 with x+y
   a maximum nonconsecutive pair sum on the cycle (x,p,y,q,r).
C) Uniform-interval certificate for 0 <= t <= 1 using fixed-point outward
   rounding and isqrt square-root bounds, plus the M0=0.004 negative control.

Only JSON is written to stdout.  No file or network access is used.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from itertools import product
from math import isqrt

Z5 = tuple(range(5))
SIGNS = (-1, 1)

# ---------------------------------------------------------------------------
# Part A: Z5 filling counts, average identity and grid checks
# ---------------------------------------------------------------------------

# Counts for one fixed center i, aggregating the two sign choices.
# Keys are (distance category, pair kind).
# Distance 0 ("interior"): squares of integer slots (4) and squares of
# partial slots (2).  Distance 2: integer-integer pairs (2) and pairs
# involving a partial slot (2).  Distance 1 ("consecutivo"): pairs
# involving a partial slot (2); integer-integer consecutive count is 0.
EXPECTED_CENTER_COUNTS = {
    ("interior", "enteros"): 4,
    ("interior", "cuadrados"): 2,
    ("distancia_2", "enteros"): 2,
    ("distancia_2", "parciales"): 2,
    ("consecutivo", "enteros"): 0,
    ("consecutivo", "parciales"): 2,
}


def nested_counts(counts):
    return {
        "interior": {
            "enteros": counts.get(("interior", "enteros"), 0),
            "cuadrados": counts.get(("interior", "cuadrados"), 0),
        },
        "distancia_2": {
            "enteros": counts.get(("distancia_2", "enteros"), 0),
            "parciales": counts.get(("distancia_2", "parciales"), 0),
        },
        "consecutivo": {
            "enteros": counts.get(("consecutivo", "enteros"), 0),
            "parciales": counts.get(("consecutivo", "parciales"), 0),
        },
    }


def build_filling(mutated=False):
    """Return {(i, sign): {coordinate: kind}} for the canonical/mutated filling."""
    filling = {}
    for i in Z5:
        for sign in SIGNS:
            if mutated and i == 0 and sign == 1:
                # Mutation: move the partial slot from i+2 to the zero center i.
                slots = {
                    (i - 1) % 5: "I",
                    (i + 1) % 5: "I",
                    i: "P",
                }
            else:
                slots = {
                    (i - 1) % 5: "I",
                    (i + 1) % 5: "I",
                    (i + 2 * sign) % 5: "P",
                }
            filling[(i, sign)] = slots
    return filling


def filling_counts(filling):
    """Count unordered pair products including squares, per center and category."""
    counts = {i: {} for i in Z5}
    for (i, _sign), slots in filling.items():
        entries = sorted(slots.items())
        for a in range(len(entries)):
            ca, ka = entries[a]
            for b in range(a, len(entries)):
                cb, kb = entries[b]
                delta = (cb - ca) % 5
                dist = min(delta, 5 - delta)
                if dist == 0:
                    cat = "interior"
                    sub = "enteros" if (ka == "I" and kb == "I") else "cuadrados"
                elif dist == 2:
                    cat = "distancia_2"
                    sub = "enteros" if (ka == "I" and kb == "I") else "parciales"
                elif dist == 1:
                    cat = "consecutivo"
                    sub = "parciales" if (ka == "P" or kb == "P") else "enteros"
                else:
                    raise AssertionError("unexpected cyclic distance")
                key = (cat, sub)
                counts[i][key] = counts[i].get(key, 0) + 1
    return counts


def check_filling(filling):
    counts = filling_counts(filling)
    mismatches = []
    all_ok = True
    for i in Z5:
        keys = set(EXPECTED_CENTER_COUNTS) | set(counts[i])
        for key in sorted(keys):
            expected = EXPECTED_CENTER_COUNTS.get(key, 0)
            observed = counts[i].get(key, 0)
            if expected != observed:
                all_ok = False
                mismatches.append({
                    "center": i,
                    "category": key[0],
                    "kind": key[1],
                    "expected": expected,
                    "observed": observed,
                })
    return {
        "ok": all_ok,
        "mismatches": mismatches,
        "observed_per_center": {
            str(i): nested_counts(counts[i]) for i in Z5
        },
    }


def supports_from_filling(filling):
    return [tuple(sorted(slots.keys())) for _key, slots in sorted(filling.items())]


def average_forms(supports, w):
    """Direct averages over the 10 patterns: pair sum, support-sum square, square sum."""
    n = len(supports)
    total_pairs = Fraction(0)
    total_sum_square = Fraction(0)
    total_square_sum = Fraction(0)
    for supp in supports:
        pair_sum = Fraction(0)
        for a in range(len(supp)):
            for b in range(a, len(supp)):
                pair_sum += w[supp[a]] * w[supp[b]]
        total_pairs += pair_sum
        s = Fraction(0)
        sqsum = Fraction(0)
        for u in supp:
            s += w[u]
            sqsum += w[u] * w[u]
        total_sum_square += s * s
        total_square_sum += sqsum
    return total_pairs / n, total_sum_square / n, total_square_sum / n


def local_bounds_hold(supports, w):
    for supp in supports:
        sq = 0
        q = 0
        for a in range(len(supp)):
            sq += w[supp[a]] * w[supp[a]]
            for b in range(a, len(supp)):
                q += w[supp[a]] * w[supp[b]]
        if q > 2 * sq:
            return False
    return True


def q_forms(w):
    q0 = sum(w[j] * w[j] for j in Z5)
    q1 = sum(w[j] * w[(j + 1) % 5] for j in Z5)
    q2 = sum(w[j] * w[(j + 2) % 5] for j in Z5)
    return q0, q1, q2


def run_A():
    canonical = build_filling(mutated=False)
    mutated = build_filling(mutated=True)
    canon_check = check_filling(canonical)
    mut_check = check_filling(mutated)
    canonical_supports = supports_from_filling(canonical)
    mutated_supports = supports_from_filling(mutated)

    grid_values = (-2, -1, 0, 1, 2)
    fail_counts = {
        "pair_identity": 0,
        "support_square_identity": 0,
        "support_squaresum_identity": 0,
        "relation_B_eq_2A_minus_sqsum": 0,
        "average_bound": 0,
        "local_bound": 0,
    }
    witnesses = {}

    def note_failure(name, w, expected=None, observed=None):
        fail_counts[name] += 1
        if name not in witnesses:
            witnesses[name] = {
                "weights": list(w),
                "expected": None if expected is None else str(expected),
                "observed": None if observed is None else str(observed),
            }

    points = 0
    for w in product(grid_values, repeat=5):
        points += 1
        avg_pairs, avg_sum_sq, avg_sqsum = average_forms(canonical_supports, w)
        q0, q1, q2 = q_forms(w)
        rhs_pairs = Fraction(3, 5) * q0 + Fraction(1, 5) * q1 + Fraction(2, 5) * q2
        rhs_sum_sq = Fraction(3, 5) * q0 + Fraction(2, 5) * q1 + Fraction(4, 5) * q2
        rhs_sqsum = Fraction(3, 5) * q0
        rhs_bound = Fraction(6, 5) * q0

        if avg_pairs != rhs_pairs:
            note_failure("pair_identity", w, rhs_pairs, avg_pairs)
        if avg_sum_sq != rhs_sum_sq:
            note_failure("support_square_identity", w, rhs_sum_sq, avg_sum_sq)
        if avg_sqsum != rhs_sqsum:
            note_failure("support_squaresum_identity", w, rhs_sqsum, avg_sqsum)
        if avg_sum_sq != 2 * avg_pairs - rhs_sqsum:
            note_failure("relation_B_eq_2A_minus_sqsum", w,
                         2 * avg_pairs - rhs_sqsum, avg_sum_sq)
        if avg_pairs > rhs_bound:
            note_failure("average_bound", w, rhs_bound, avg_pairs)
        if not local_bounds_hold(canonical_supports, w):
            note_failure("local_bound", w)

    # Real negative control for the identity: use the mutated filling and
    # find a grid point where its pair average disagrees with the canonical RHS.
    mut_witness = None
    for w in product(grid_values, repeat=5):
        avg_mut, _s, _q = average_forms(mutated_supports, w)
        q0, q1, q2 = q_forms(w)
        rhs_pairs = Fraction(3, 5) * q0 + Fraction(1, 5) * q1 + Fraction(2, 5) * q2
        if avg_mut != rhs_pairs:
            mut_witness = {
                "weights": list(w),
                "canonical_rhs": str(rhs_pairs),
                "mutated_average_pair_sum": str(avg_mut),
            }
            break

    mutated_detected = (not mut_check["ok"]) and (mut_witness is not None)
    grid_ok = all(v == 0 for v in fail_counts.values())
    ok = bool(canon_check["ok"] and mutated_detected and grid_ok)

    return {
        "ok": ok,
        "filling": {
            "pattern": "integers at i-1 and i+1, partial at i+2*sign, all other slots zero",
            "expected_phrase": {
                "interior": "4 enteros + 2 cuadrados",
                "distancia_2": "2 enteros + 2 parciales",
                "consecutivo": "2 parciales",
            },
            "expected_counts_per_center": nested_counts(EXPECTED_CENTER_COUNTS),
            "interior_note": "distance-0 pairs over both signs: 4 squares on integer slots plus 2 squares on partial slots",
            "observed_canonical_per_center": canon_check["observed_per_center"],
            "canonical_counts_match": bool(canon_check["ok"]),
            "canonical_mismatches": canon_check["mismatches"],
            "negative_control_mutated_filling": {
                "mutation": "for center i=0 and sign=+1, move the partial slot from i+2=2 to the zero center i=0",
                "detected": bool(mutated_detected),
                "counts_match_expected": bool(mut_check["ok"]),
                "count_mismatches": mut_check["mismatches"],
                "identity_witness": mut_witness,
            },
        },
        "average_identity_grid": {
            "weights_grid": list(grid_values),
            "grid_points_checked": points,
            "definitions": {
                "Q0": "sum_j w_j^2",
                "Q1": "sum_j w_j*w_(j+1)",
                "Q2": "sum_j w_j*w_(j+2)",
                "A": "average over 10 patterns of unordered pair sums including squares",
                "B": "average over 10 patterns of (support sum)^2",
                "Sq": "average over 10 patterns of sum of squared support weights",
            },
            "pair_identity_rhs": "3/5*Q0 + 1/5*Q1 + 2/5*Q2",
            "pair_identity": bool(fail_counts["pair_identity"] == 0),
            "support_square_rhs": "3/5*Q0 + 2/5*Q1 + 4/5*Q2",
            "support_square_identity": bool(fail_counts["support_square_identity"] == 0),
            "support_squaresum_rhs": "3/5*Q0",
            "support_squaresum_identity": bool(fail_counts["support_squaresum_identity"] == 0),
            "relation_B_eq_2A_minus_sqsum": bool(fail_counts["relation_B_eq_2A_minus_sqsum"] == 0),
            "local_bound_rhs": "each pattern pair sum <= 2*(sum of squared support weights)",
            "local_bound_holds_all_grid": bool(fail_counts["local_bound"] == 0),
            "average_bound_rhs": "6/5*Q0",
            "average_bound_holds_all_grid": bool(fail_counts["average_bound"] == 0),
            "failure_counts": fail_counts,
            "failure_witnesses": witnesses,
        },
    }


# ---------------------------------------------------------------------------
# Part B: exact enumeration of quintuples in 0..10
# ---------------------------------------------------------------------------

def evaluate_B_tuple(t):
    x, p, y, q, r = t
    nonconsecutive_sums = {
        "x+y": x + y,
        "x+q": x + q,
        "p+q": p + q,
        "p+r": p + r,
        "y+r": y + r,
    }
    condition = (x + y) >= max(nonconsecutive_sums.values())
    edge_sum = x * p + p * y + y * q + q * r + r * x
    total = p + q + r
    left1 = 9 * edge_sum
    right1 = 5 * total * total
    out = {
        "tuple_x_p_y_q_r": [x, p, y, q, r],
        "nonconsecutive_sums": nonconsecutive_sums,
        "condition_x_plus_y_is_max_nonconsecutive": bool(condition),
        "P": edge_sum,
        "p_plus_q_plus_r": total,
        "ineq1": {
            "9P": left1,
            "5(p+q+r)^2": right1,
            "holds": bool(left1 >= right1),
            "equality": bool(left1 == right1),
            "slack_fraction": str(Fraction(left1 - right1, 9)),
        },
    }
    if p == 0:
        left2 = 4 * edge_sum
        right2 = 3 * (q + r) * (q + r)
        out["ineq2_p_zero"] = {
            "4P": left2,
            "3(q+r)^2": right2,
            "holds": bool(left2 >= right2),
            "equality": bool(left2 == right2),
            "slack_fraction": str(Fraction(left2 - right2, 4)),
        }
    return out


def run_B():
    total_tuples = 0
    admissible = 0
    p_zero = 0
    violations1 = 0
    violations1_samples = []
    violations2 = 0
    violations2_samples = []
    min_slack1 = None
    argmin1 = None
    equality1 = 0
    min_slack2 = None
    argmin2 = None
    equality2 = 0

    for x, p, y, q, r in product(range(11), repeat=5):
        total_tuples += 1
        S = x + y
        # Nonconsecutive pairs on the cycle (x,p,y,q,r): (x,y), (x,q),
        # (p,q), (p,r), (y,r).  The pair (x,y) has sum S trivially.
        if (S < x + q) or (S < p + q) or (S < p + r) or (S < y + r):
            continue
        admissible += 1
        P = x * p + p * y + y * q + q * r + r * x
        A = p + q + r
        slack1 = 9 * P - 5 * A * A
        if slack1 < 0:
            violations1 += 1
            if len(violations1_samples) < 16:
                violations1_samples.append([x, p, y, q, r])
        if min_slack1 is None or slack1 < min_slack1:
            min_slack1 = slack1
            argmin1 = [x, p, y, q, r]
        if slack1 == 0:
            equality1 += 1
        if p == 0:
            p_zero += 1
            B = q + r
            slack2 = 4 * P - 3 * B * B
            if slack2 < 0:
                violations2 += 1
                if len(violations2_samples) < 16:
                    violations2_samples.append([x, p, y, q, r])
            if min_slack2 is None or slack2 < min_slack2:
                min_slack2 = slack2
                argmin2 = [x, p, y, q, r]
            if slack2 == 0:
                equality2 += 1

    neg1 = evaluate_B_tuple((1, 2, 1, 1, 1))
    neg1["violates_ineq1"] = not neg1["ineq1"]["holds"]
    neg1["negative_control_detected"] = (
        (not neg1["condition_x_plus_y_is_max_nonconsecutive"])
        and neg1["violates_ineq1"]
    )
    neg2 = evaluate_B_tuple((0, 0, 0, 1, 1))
    neg2["violates_ineq2_p_zero"] = (
        "ineq2_p_zero" in neg2 and (not neg2["ineq2_p_zero"]["holds"])
    )
    neg2["negative_control_detected"] = (
        (not neg2["condition_x_plus_y_is_max_nonconsecutive"])
        and neg2["violates_ineq2_p_zero"]
    )
    sharp1 = evaluate_B_tuple((1, 1, 1, 1, 1))
    sharp2 = evaluate_B_tuple((1, 0, 1, 1, 1))

    sharp_ok = bool(
        sharp1["condition_x_plus_y_is_max_nonconsecutive"]
        and sharp1["ineq1"]["holds"]
        and sharp1["ineq1"]["equality"]
        and sharp2["condition_x_plus_y_is_max_nonconsecutive"]
        and ("ineq2_p_zero" in sharp2)
        and sharp2["ineq2_p_zero"]["holds"]
        and sharp2["ineq2_p_zero"]["equality"]
    )
    ok = bool(
        violations1 == 0
        and violations2 == 0
        and neg1["negative_control_detected"]
        and neg2["negative_control_detected"]
        and sharp_ok
    )

    return {
        "ok": ok,
        "range": [0, 10],
        "total_quintuples": total_tuples,
        "condition": "cyclic order (x,p,y,q,r); x+y >= x+q, p+q, p+r, y+r",
        "admissible_count": admissible,
        "ineq1": {
            "statement": "P = xp+py+yq+qr+rx >= 5/9*(p+q+r)^2",
            "checked": admissible,
            "violations": violations1,
            "violation_samples": violations1_samples,
            "holds": bool(violations1 == 0),
            "min_slack_fraction": None if min_slack1 is None else str(Fraction(min_slack1, 9)),
            "min_slack_9P_minus_5A2": min_slack1,
            "argmin": argmin1,
            "equality_count": equality1,
        },
        "ineq2_p_zero": {
            "statement": "if p=0, P >= 3/4*(q+r)^2",
            "checked": p_zero,
            "violations": violations2,
            "violation_samples": violations2_samples,
            "holds": bool(violations2 == 0),
            "min_slack_fraction": None if min_slack2 is None else str(Fraction(min_slack2, 4)),
            "min_slack_4P_minus_3B2": min_slack2,
            "argmin": argmin2,
            "equality_count": equality2,
        },
        "sharp_examples": {
            "ineq1_all_ones": sharp1,
            "ineq2_p_zero_sharp": sharp2,
            "sharp_checks_ok": sharp_ok,
        },
        "negative_controls": {
            "ineq1_outside_condition": neg1,
            "ineq2_p_zero_outside_condition": neg2,
        },
    }


# ---------------------------------------------------------------------------
# Part C: uniform fixed-point interval certificate
# ---------------------------------------------------------------------------

SCALE = 10 ** 12
N_INTERVALS = 10000
STEP = SCALE // N_INTERVALS
assert SCALE % N_INTERVALS == 0

# Constants scaled by SCALE = 10^12 (all exact).
C_0965 = 96_500_000_000          # 0.0965
C_193 = 193_000_000_000           # 0.193
C_281 = 281_000_000_000           # 0.281
C_1155 = 1_155_000_000_000        # 1.155
C_1342 = 1_342_000_000_000        # 1.342
C_193_SQ = 37_249_000_000         # 0.193^2
LIMIT_SCALED = 500_000_000        # 0.0005
M0_CERT_SCALED = 2_555_000_000    # 0.002555
M0_MUT_SCALED = 4_000_000_000     # 0.004


def ceil_div(a, b):
    """Ceiling of a/b for a >= 0 and b > 0."""
    return (a + b - 1) // b


def scaled_decimal(value_scaled):
    if value_scaled is None:
        return None
    sign = ""
    if value_scaled < 0:
        sign = "-"
        value_scaled = -value_scaled
    whole, frac = divmod(value_scaled, SCALE)
    return f"{sign}{whole}.{frac:012d}"


def sqrt_lower_scaled(x_scaled):
    """Return floor(SCALE*sqrt(x_scaled/SCALE)), a lower bound."""
    if x_scaled <= 0:
        return 0
    return isqrt(x_scaled * SCALE)


def sqrt_upper_scaled(x_scaled):
    """Return an integer U with U/SCALE >= sqrt(x_scaled/SCALE)."""
    if x_scaled <= 0:
        return 0
    return isqrt(x_scaled * SCALE) + 1


def ratio_floor_scaled(num_scaled, den_scaled):
    """Lower bound on SCALE*(num/den), or 0 if the denominator is unusable."""
    if num_scaled <= 0 or den_scaled <= 0:
        return 0
    return (num_scaled * SCALE) // den_scaled


def ratio_ceil_scaled(num_scaled, den_scaled):
    """Upper bound on SCALE*(num/den); den_scaled must be positive."""
    return ceil_div(num_scaled * SCALE, den_scaled)


def interval_bound(k, m_scaled):
    """Rigorous enclosure of all quantities on t in [k/N, (k+1)/N]."""
    t_lo = k * STEP
    t_hi = (k + 1) * STEP

    # U = M0*(1-t) decreases with t; T = M0*t increases with t.
    u_lo = (m_scaled * (SCALE - t_hi)) // SCALE
    u_hi = ceil_div(m_scaled * (SCALE - t_lo), SCALE)
    T_lo = (m_scaled * t_lo) // SCALE
    T_hi = ceil_div(m_scaled * t_hi, SCALE)

    sqrtT_lo = sqrt_lower_scaled(T_lo)
    sqrtT_hi = sqrt_upper_scaled(T_hi)

    # h is the smaller root of 0.0965*h - h^2/4 = U:
    # h = 0.193 - sqrt(0.193^2 - 4*U), increasing in U.
    v_lo = C_193_SQ - 4 * u_hi   # lower bound on 0.193^2 - 4U
    v_hi = C_193_SQ - 4 * u_lo   # upper bound on 0.193^2 - 4U
    base = {
        "valid": False,
        "t_lo_scaled": t_lo,
        "t_hi_scaled": t_hi,
        "u_lo": u_lo,
        "u_hi": u_hi,
        "T_lo": T_lo,
        "T_hi": T_hi,
        "sqrtT_lo": sqrtT_lo,
        "sqrtT_hi": sqrtT_hi,
    }
    if v_lo < 0 or v_hi < 0:
        base["reason"] = "0.193^2 - 4U negative on interval"
        return base

    h_lo = C_193 - sqrt_upper_scaled(v_hi)
    if h_lo < 0:
        h_lo = 0
    h_hi = C_193 - sqrt_lower_scaled(v_lo)
    if h_hi < h_lo:
        base["reason"] = "inconsistent h enclosure"
        return base

    d1_lo = C_193 - h_hi - sqrtT_hi
    d2_arg_lo = C_0965 - h_hi
    d3_lo = C_193 - h_hi
    d4_lo = C_281 - h_hi
    if d1_lo <= 0 or d2_arg_lo <= 0 or d3_lo <= 0 or d4_lo <= 0:
        base["reason"] = "nonpositive denominator lower bound"
        base["h_lo"] = h_lo
        base["h_hi"] = h_hi
        return base
    d2_lo = (C_193 * d2_arg_lo) // SCALE
    if d2_lo <= 0:
        base["reason"] = "nonpositive scaled second denominator lower bound"
        base["h_lo"] = h_lo
        base["h_hi"] = h_hi
        return base

    # Upper bounds for the four terms of C; numerators up, denominators down.
    c1_hi = ratio_ceil_scaled(SCALE, d1_lo)
    c2_hi = ratio_ceil_scaled(2 * sqrtT_hi, d2_lo)
    c3_hi = ratio_ceil_scaled(C_1155, d3_lo)
    c4_hi = ratio_ceil_scaled(C_1342, d4_lo)
    C_hi = max(c1_hi, c2_hi, c3_hi, c4_hi)

    # Lower bounds for the four terms of C; numerators down, denominators up.
    d1_up = C_193 - h_lo - sqrtT_lo
    d2_arg_up = C_0965 - h_lo
    d3_up = C_193 - h_lo
    d4_up = C_281 - h_lo
    d2_up = ceil_div(C_193 * d2_arg_up, SCALE) if d2_arg_up > 0 else 0
    c1_lo = ratio_floor_scaled(SCALE, d1_up)
    c2_lo = ratio_floor_scaled(2 * sqrtT_lo, d2_up)
    c3_lo = ratio_floor_scaled(C_1155, d3_up)
    c4_lo = ratio_floor_scaled(C_1342, d4_up)
    C_lo = max(c1_lo, c2_lo, c3_lo, c4_lo)

    # F = h^2/4 + C*sqrt(T)*U.  All factors are nonnegative.
    hterm_hi = ceil_div(h_hi * h_hi, 4 * SCALE)
    prod_hi_1 = ceil_div(C_hi * sqrtT_hi, SCALE)
    prod_hi_2 = ceil_div(prod_hi_1 * u_hi, SCALE)
    F_hi = hterm_hi + prod_hi_2

    hterm_lo = (h_lo * h_lo) // (4 * SCALE)
    prod_lo_1 = (C_lo * sqrtT_lo) // SCALE
    prod_lo_2 = (prod_lo_1 * u_lo) // SCALE
    F_lo = hterm_lo + prod_lo_2

    return {
        "valid": True,
        "t_lo_scaled": t_lo,
        "t_hi_scaled": t_hi,
        "u_lo": u_lo,
        "u_hi": u_hi,
        "T_lo": T_lo,
        "T_hi": T_hi,
        "sqrtT_lo": sqrtT_lo,
        "sqrtT_hi": sqrtT_hi,
        "h_lo": h_lo,
        "h_hi": h_hi,
        "C_lo": C_lo,
        "C_hi": C_hi,
        "F_lo": F_lo,
        "F_hi": F_hi,
    }


def interval_record(k, bound):
    rec = {
        "interval_index": k,
        "t_lo_fraction": f"{k}/{N_INTERVALS}",
        "t_hi_fraction": f"{k + 1}/{N_INTERVALS}",
        "t_lo_decimal": scaled_decimal(k * STEP),
        "t_hi_decimal": scaled_decimal((k + 1) * STEP),
        "valid_interval": bool(bound.get("valid")),
    }
    if bound.get("valid"):
        rec.update({
            "F_upper_scaled": bound["F_hi"],
            "F_upper_fraction": f"{bound['F_hi']}/{SCALE}",
            "F_upper_decimal": scaled_decimal(bound["F_hi"]),
            "F_lower_scaled": bound["F_lo"],
            "F_lower_fraction": f"{bound['F_lo']}/{SCALE}",
            "F_lower_decimal": scaled_decimal(bound["F_lo"]),
            "limit_scaled": LIMIT_SCALED,
            "is_below_limit": bool(bound["F_hi"] < LIMIT_SCALED),
            "exceeds_or_equals_limit": bool(bound["F_hi"] >= LIMIT_SCALED),
            "C_upper_scaled": bound["C_hi"],
            "C_upper_decimal": scaled_decimal(bound["C_hi"]),
            "h_lower_scaled": bound["h_lo"],
            "h_upper_scaled": bound["h_hi"],
            "h_upper_decimal": scaled_decimal(bound["h_hi"]),
            "sqrtT_upper_scaled": bound["sqrtT_hi"],
            "U_upper_scaled": bound["u_hi"],
        })
    else:
        rec.update({
            "F_upper_scaled": None,
            "F_upper_fraction": None,
            "F_upper_decimal": None,
            "F_lower_scaled": None,
            "F_lower_fraction": None,
            "F_lower_decimal": None,
            "limit_scaled": LIMIT_SCALED,
            "is_below_limit": False,
            "exceeds_or_equals_limit": None,
            "reason": bound.get("reason", "invalid interval"),
        })
    return rec


def certify_C(m_scaled, collect_all=False):
    fail_count = 0
    first_fail = None
    last_fail = None
    worst_fail = None
    worst_fail_F = None
    failures = []
    samples = []

    best_hi = None
    best_hi_k = None
    best_hi_bound = None
    best_lo = None
    best_lo_k = None
    best_lo_bound = None

    for k in range(N_INTERVALS):
        bound = interval_bound(k, m_scaled)
        valid = bool(bound.get("valid"))
        if valid:
            if best_hi is None or bound["F_hi"] > best_hi:
                best_hi = bound["F_hi"]
                best_hi_k = k
                best_hi_bound = bound
            if best_lo is None or bound["F_lo"] > best_lo:
                best_lo = bound["F_lo"]
                best_lo_k = k
                best_lo_bound = bound

        passed = valid and (bound["F_hi"] < LIMIT_SCALED)
        if not passed:
            fail_count += 1
            rec = interval_record(k, bound)
            if first_fail is None:
                first_fail = rec
            last_fail = rec
            if valid:
                if worst_fail is None or bound["F_hi"] > worst_fail_F:
                    worst_fail_F = bound["F_hi"]
                    worst_fail = rec
            elif worst_fail is None:
                worst_fail = rec
            if collect_all:
                failures.append(rec)
            elif len(samples) < 8:
                samples.append(rec)

    max_upper = None
    if best_hi is not None:
        max_upper = {
            "F_upper_scaled": best_hi,
            "F_upper_fraction": f"{best_hi}/{SCALE}",
            "F_upper_decimal": scaled_decimal(best_hi),
            "strictly_below_limit": bool(best_hi < LIMIT_SCALED),
            "margin_to_limit_scaled": LIMIT_SCALED - best_hi,
            "margin_to_limit_decimal": scaled_decimal(LIMIT_SCALED - best_hi),
            "interval": interval_record(best_hi_k, best_hi_bound),
        }

    max_lower = None
    if best_lo is not None:
        max_lower = {
            "F_lower_scaled": best_lo,
            "F_lower_fraction": f"{best_lo}/{SCALE}",
            "F_lower_decimal": scaled_decimal(best_lo),
            "interval_index": best_lo_k,
            "t_lo_fraction": f"{best_lo_k}/{N_INTERVALS}",
            "t_hi_fraction": f"{best_lo_k + 1}/{N_INTERVALS}",
            "t_lo_decimal": scaled_decimal(best_lo_k * STEP),
            "t_hi_decimal": scaled_decimal((best_lo_k + 1) * STEP),
        }

    result = {
        "M0_scaled": m_scaled,
        "M0_decimal": scaled_decimal(m_scaled),
        "uniform_intervals": N_INTERVALS,
        "uniform_width_fraction": f"1/{N_INTERVALS}",
        "fixed_point_scale": SCALE,
        "limit_scaled": LIMIT_SCALED,
        "limit_fraction": f"{LIMIT_SCALED}/{SCALE}",
        "limit_decimal": scaled_decimal(LIMIT_SCALED),
        "all_intervals_strictly_below_limit": bool(fail_count == 0),
        "intervals_failing": fail_count,
        "max_F_upper_bound": max_upper,
        "max_F_lower_bound_on_max": max_lower,
        "first_failure": first_fail,
        "last_failure": last_fail,
        "worst_failure": worst_fail,
    }
    if collect_all:
        result["failed_intervals"] = failures
    else:
        result["failure_samples"] = samples
    return result


def run_C():
    cert = certify_C(M0_CERT_SCALED, collect_all=True)
    mut = certify_C(M0_MUT_SCALED, collect_all=False)
    mut_rejected = bool(
        (not mut["all_intervals_strictly_below_limit"])
        and mut["intervals_failing"] > 0
    )
    ok = bool(cert["all_intervals_strictly_below_limit"] and mut_rejected)
    return {
        "ok": ok,
        "statement": (
            "For all 0<=t<=1 with M0=0.002555: U=M0(1-t), T=M0*t, "
            "h is the smaller root of 0.0965*h-h^2/4=U, "
            "C=max(1/(0.193-h-sqrt(T)), 2sqrt(T)/(0.193*(0.0965-h)), "
            "1.155/(0.193-h), 1.342/(0.281-h)), "
            "and F=h^2/4+C*sqrt(T)*U < 0.0005."
        ),
        "constants": {
            "M0_certificate_decimal": scaled_decimal(M0_CERT_SCALED),
            "M0_certificate_scaled": M0_CERT_SCALED,
            "M0_mutation_decimal": scaled_decimal(M0_MUT_SCALED),
            "M0_mutation_scaled": M0_MUT_SCALED,
            "limit_decimal": scaled_decimal(LIMIT_SCALED),
            "limit_scaled": LIMIT_SCALED,
        },
        "method": {
            "uniform_intervals": N_INTERVALS,
            "interval_width": f"1/{N_INTERVALS}",
            "fixed_point_scale": SCALE,
            "rounding": (
                "Nonnegative fixed-point integer arithmetic scaled by 10^12; "
                "sqrt lower=isqrt(x*SCALE), sqrt upper=isqrt(x*SCALE)+1; "
                "all products and quotients rounded outward (floor for lower, "
                "ceil for upper); strict test F_upper_scaled < 500000000."
            ),
            "h_enclosure": (
                "h=0.193-sqrt(0.193^2-4U), increasing in U; lower bound uses "
                "sqrt upper at U_lower, upper bound uses sqrt lower at U_upper."
            ),
            "C_enclosure": (
                "Each of the four terms is upper bounded by numerator upper "
                "over denominator lower; C_upper=max of the four upper bounds."
            ),
            "failure_reporting": (
                "Every failed interval is reported; the main certificate "
                "includes the complete failed_intervals list and worst_failure. "
                "The M0=0.004 mutation reports first, last, worst, and samples."
            ),
        },
        "certificate_M0_0.002555": cert,
        "negative_control_M0_0.004": {
            "expected": "rejected: at least one interval has F_upper >= 0.0005",
            "rejected": mut_rejected,
            "result": mut,
        },
    }


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    result_A = run_A()
    result_B = run_B()
    result_C = run_C()
    ok = bool(result_A["ok"] and result_B["ok"] and result_C["ok"])
    result = {
        "script": "checks/verify_radio_c3.py",
        "ok": ok,
        "summary": {
            "A_ok": bool(result_A["ok"]),
            "B_ok": bool(result_B["ok"]),
            "C_ok": bool(result_C["ok"]),
            "A_canonical_filling_ok": bool(
                result_A["filling"]["canonical_counts_match"]
            ),
            "A_mutated_filling_detected": bool(
                result_A["filling"]["negative_control_mutated_filling"]["detected"]
            ),
            "A_average_identity_and_bound_ok": bool(
                result_A["average_identity_grid"]["pair_identity"]
                and result_A["average_identity_grid"]["average_bound_holds_all_grid"]
            ),
            "B_ineq1_violations": result_B["ineq1"]["violations"],
            "B_ineq2_violations": result_B["ineq2_p_zero"]["violations"],
            "C_certificate_all_below_limit": bool(
                result_C["certificate_M0_0.002555"]["all_intervals_strictly_below_limit"]
            ),
            "C_M0_0.004_rejected": bool(
                result_C["negative_control_M0_0.004"]["rejected"]
            ),
        },
        "A": result_A,
        "B": result_B,
        "C": result_C,
    }
    return result


if __name__ == "__main__":
    try:
        output = main()
    except Exception as exc:  # keep stdout valid JSON even on unexpected errors
        output = {
            "script": "checks/verify_radio_c3.py",
            "ok": False,
            "error": f"{type(exc).__name__}: {exc}",
        }
        print(json.dumps(output, ensure_ascii=True, sort_keys=True, indent=2))
        sys.exit(1)
    print(json.dumps(output, ensure_ascii=True, sort_keys=True, indent=2))
    sys.exit(0 if output["ok"] else 1)
