#!/usr/bin/env python3
"""Blind basic verifier for triples in H(3,3).

Stdlib only.  Starting from scratch it enumerates all 2925 unordered triples
of distinct words in {0,1,2}^3, applies the two filters, checks the canonical
forms and their counts, verifies the exact polynomial elimination over
Q[a,b]/(a^2 + a*b + b^2 - 3), and includes built-in mutation checks.
The program writes JSON to stdout and exits nonzero on any failure.
"""

from __future__ import annotations

import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

ALPHABET = (0, 1, 2)
ALPHABET_SET = frozenset(ALPHABET)
DIM = 3
VERTICES = tuple(product(ALPHABET, repeat=DIM))


# ---------------------------------------------------------------------------
# H(3,3) geometry
# ---------------------------------------------------------------------------

def hamming(u, v):
    return sum(1 for x, y in zip(u, v) if x != y)


def common_neighbors_distance_one(u, v):
    """Common neighbours in the Hamming graph H(3,3)."""
    return tuple(
        w for w in VERTICES
        if hamming(u, w) == 1 and hamming(v, w) == 1
    )


def build_coordinate_lines():
    lines = []
    for varying_coordinate in range(DIM):
        fixed_coordinates = [c for c in range(DIM) if c != varying_coordinate]
        for fixed_values in product(ALPHABET, repeat=2):
            points = []
            for value in ALPHABET:
                word = [0, 0, 0]
                word[varying_coordinate] = value
                for index, coordinate in enumerate(fixed_coordinates):
                    word[coordinate] = fixed_values[index]
                points.append(tuple(word))
            lines.append(tuple(points))
    return tuple(lines)


COORDINATE_LINES = build_coordinate_lines()
COORDINATE_LINE_SETS = frozenset(frozenset(line) for line in COORDINATE_LINES)


def check_geometry():
    pair_distance_counts = Counter()
    d2_common_hist = Counter()
    d2_bad_count = 0
    d2_bad_samples = []

    for u, v in combinations(VERTICES, 2):
        distance = hamming(u, v)
        pair_distance_counts[distance] += 1
        if distance == 2:
            common = common_neighbors_distance_one(u, v)
            d2_common_hist[len(common)] += 1
            if len(common) != 2:
                d2_bad_count += 1
                if len(d2_bad_samples) < 5:
                    d2_bad_samples.append({
                        "pair": [list(u), list(v)],
                        "common_neighbors": [list(w) for w in common],
                    })

    lines_ok = (
        len(COORDINATE_LINES) == 27
        and len(COORDINATE_LINE_SETS) == 27
    )
    if lines_ok:
        for line in COORDINATE_LINES:
            if len(line) != 3 or len(set(line)) != 3:
                lines_ok = False
                break
            varying = [
                c for c in range(DIM)
                if len({word[c] for word in line}) > 1
            ]
            if len(varying) != 1:
                lines_ok = False
                break
            varying_coordinate = varying[0]
            if sorted(word[varying_coordinate] for word in line) != [0, 1, 2]:
                lines_ok = False
                break
            other = [c for c in range(DIM) if c != varying_coordinate]
            fixed_pairs = {
                (word[other[0]], word[other[1]]) for word in line
            }
            if len(fixed_pairs) != 1:
                lines_ok = False
                break
            if any(
                hamming(a, b) != 1
                for a, b in combinations(line, 2)
            ):
                lines_ok = False
                break

    return {
        "pair_distance_counts": pair_distance_counts,
        "d2_common_hist": d2_common_hist,
        "d2_bad_count": d2_bad_count,
        "d2_bad_samples": d2_bad_samples,
        "lines_ok": lines_ok,
    }


# ---------------------------------------------------------------------------
# Canonical forms
# ---------------------------------------------------------------------------

def cyclic_permutation_sign(sequence):
    sequence = tuple(sequence)
    if sequence in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        return 1
    if sequence in ((0, 2, 1), (2, 1, 0), (1, 0, 2)):
        return -1
    raise ValueError("not a permutation of 0,1,2: {!r}".format(sequence))


def cyclic_change_sign(old, new):
    delta = (new - old) % 3
    if delta == 1:
        return 1, delta
    if delta == 2:
        return -1, delta
    raise ValueError("letters do not change: old={!r}, new={!r}".format(old, new))


def canonical_type_a(triple):
    """Type A: unique adjacent pair, third at distance 3 from both.

    The varying coordinate of the pair is moved to the first position.  The
    third word must use the omitted symbol there and change both remaining
    letters.  Return the sign-equality subclass, or None if the canonical
    conditions fail.
    """
    triple = tuple(triple)
    adjacent_pairs = []
    for i, j in combinations(range(3), 2):
        if hamming(triple[i], triple[j]) == 1:
            adjacent_pairs.append((i, j))

    if len(adjacent_pairs) != 1:
        return None

    i, j = adjacent_pairs[0]
    k = 3 - i - j
    p, q, r = triple[i], triple[j], triple[k]

    if hamming(p, r) != 3 or hamming(q, r) != 3:
        return None

    varying = [c for c in range(DIM) if p[c] != q[c]]
    if len(varying) != 1:
        return None
    d = varying[0]
    others = [c for c in range(DIM) if c != d]

    if any(p[c] != q[c] for c in others):
        return None

    used = {p[d], q[d]}
    if len(used) != 2 or not used <= ALPHABET_SET:
        return None
    omitted_set = ALPHABET_SET - used
    if len(omitted_set) != 1:
        return None
    omitted = next(iter(omitted_set))

    if r[d] != omitted:
        return None

    signs = []
    deltas = []
    for c in others:
        if r[c] == p[c]:
            return None
        sign, delta = cyclic_change_sign(p[c], r[c])
        signs.append(sign)
        deltas.append(delta)

    order = (d,) + tuple(others)
    cp = tuple(p[c] for c in order)
    cq = tuple(q[c] for c in order)
    cr = tuple(r[c] for c in order)

    if cp[0] > cq[0]:
        cp, cq = cq, cp

    # Explicit check on the reordered canonical representative.
    if cp[1:] != cq[1:]:
        return None
    if cr[0] in (cp[0], cq[0]):
        return None
    if cr[1] == cp[1] or cr[2] == cp[2]:
        return None

    same_sign = signs[0] == signs[1]
    key = "type_a_same_sign" if same_sign else "type_a_opposite_sign"
    info = {
        "key": key,
        "variable_coordinate": d,
        "canonical_triple": [list(cp), list(cq), list(cr)],
        "omitted_symbol": omitted,
        "change_signs": signs,
        "change_deltas": deltas,
        "same_sign": same_sign,
    }
    return key, info


def canonical_type_b(triple):
    """Type B: all three pairwise Hamming distances are 3.

    Sort rows by the first coordinate, so the first column is (0,1,2).  Each
    column is then a permutation of (0,1,2); record the cyclic signs of all
    three column permutations.
    """
    triple = tuple(triple)
    if len(set(triple)) != 3:
        return None
    for u, v in combinations(triple, 2):
        if hamming(u, v) != 3:
            return None

    rows = tuple(sorted(triple))
    columns = []
    signs = []
    for c in range(DIM):
        sequence = tuple(row[c] for row in rows)
        if len(sequence) != 3 or set(sequence) != ALPHABET_SET:
            return None
        columns.append(sequence)
        signs.append(cyclic_permutation_sign(sequence))

    if columns[0] != (0, 1, 2):
        return None

    pattern = "".join("+" if sign > 0 else "-" for sign in signs)
    key = "type_b_" + pattern
    info = {
        "key": key,
        "rows": [list(row) for row in rows],
        "column_permutations": [list(column) for column in columns],
        "column_signs": signs,
        "cyclic_pattern": pattern,
        "plus_count": sum(1 for sign in signs if sign > 0),
    }
    return key, info


# ---------------------------------------------------------------------------
# Triple enumeration and filtering
# ---------------------------------------------------------------------------

def analyze_triples():
    total = 0
    discard_d2 = 0
    discard_line = 0
    survivors = 0

    profile_counts = Counter()
    class_counts = Counter()
    type_b_pattern_counts = Counter()
    type_b_plus_counts = Counter()
    canonical_failures = []

    d2_pair_checks = 0
    d2_pair_bad_count = 0
    d2_pair_bad_samples = []

    example_raw = {}
    example_infos = {}

    for triple in combinations(VERTICES, 3):
        total += 1
        has_d2 = False
        for i, j in combinations(range(3), 2):
            u, v = triple[i], triple[j]
            if hamming(u, v) == 2:
                has_d2 = True
                d2_pair_checks += 1
                common = common_neighbors_distance_one(u, v)
                if len(common) != 2:
                    d2_pair_bad_count += 1
                    if len(d2_pair_bad_samples) < 5:
                        d2_pair_bad_samples.append({
                            "triple": [list(word) for word in triple],
                            "pair": [list(u), list(v)],
                            "common_neighbors": [list(w) for w in common],
                        })

        if has_d2:
            discard_d2 += 1
            continue

        if frozenset(triple) in COORDINATE_LINE_SETS:
            discard_line += 1
            continue

        survivors += 1
        profile = tuple(sorted(
            hamming(u, v) for u, v in combinations(triple, 2)
        ))
        profile_counts[profile] += 1

        info = None
        key = None
        if profile == (1, 3, 3):
            result = canonical_type_a(triple)
            if result is None:
                canonical_failures.append({
                    "triple": [list(word) for word in triple],
                    "reason": "type A canonical verification failed",
                })
                continue
            key, info = result
            class_counts[key] += 1
        elif profile == (3, 3, 3):
            result = canonical_type_b(triple)
            if result is None:
                canonical_failures.append({
                    "triple": [list(word) for word in triple],
                    "reason": "type B canonical verification failed",
                })
                continue
            key, info = result
            class_counts[key] += 1
            type_b_pattern_counts[info["cyclic_pattern"]] += 1
            type_b_plus_counts[str(info["plus_count"])] += 1
        else:
            canonical_failures.append({
                "triple": [list(word) for word in triple],
                "reason": "unexpected distance profile {}".format(profile),
            })
            continue

        if key not in example_raw:
            example_raw[key] = triple
            example_infos[key] = info

    return {
        "total": total,
        "discard_d2": discard_d2,
        "discard_line": discard_line,
        "survivors": survivors,
        "profile_counts": profile_counts,
        "class_counts": class_counts,
        "type_b_pattern_counts": type_b_pattern_counts,
        "type_b_plus_counts": type_b_plus_counts,
        "canonical_failures": canonical_failures,
        "d2_pair_checks": d2_pair_checks,
        "d2_pair_bad_count": d2_pair_bad_count,
        "d2_pair_bad_samples": d2_pair_bad_samples,
        "example_raw": example_raw,
        "example_infos": example_infos,
    }


# ---------------------------------------------------------------------------
# Exact polynomial arithmetic in Q[a,b] -- stdlib only, no sympy
# A bivariate polynomial is a dict {(a_degree, b_degree): Fraction}.
# ---------------------------------------------------------------------------

def poly_clean(p):
    return {
        monomial: Fraction(coefficient)
        for monomial, coefficient in p.items()
        if Fraction(coefficient) != 0
    }


def poly_const(value):
    return poly_clean({(0, 0): Fraction(value)})


def poly_add(p, q):
    out = dict(p)
    for monomial, coefficient in q.items():
        out[monomial] = out.get(monomial, Fraction(0)) + coefficient
    return poly_clean(out)


def poly_sub(p, q):
    out = dict(p)
    for monomial, coefficient in q.items():
        out[monomial] = out.get(monomial, Fraction(0)) - coefficient
    return poly_clean(out)


def poly_scale(p, scalar):
    scalar = Fraction(scalar)
    if scalar == 0:
        return {}
    return poly_clean({
        monomial: coefficient * scalar
        for monomial, coefficient in p.items()
    })


def poly_mul(p, q):
    out = {}
    for (i1, j1), c1 in p.items():
        for (i2, j2), c2 in q.items():
            monomial = (i1 + i2, j1 + j2)
            out[monomial] = out.get(monomial, Fraction(0)) + c1 * c2
    return poly_clean(out)


def reduce_mod_conic(p):
    """Canonical reduction modulo a^2 + a*b + b^2 - 3.

    Uses the monic rewrite rule a^2 -> 3 - a*b - b^2, yielding the unique
    normal form with a-degree at most 1.
    """
    cur = poly_clean(p)
    while True:
        reducible = [
            monomial for monomial in cur if monomial[0] >= 2
        ]
        if not reducible:
            break
        i, j = max(reducible)
        coefficient = cur.pop((i, j))
        replacements = (
            ((i - 2, j), 3 * coefficient),
            ((i - 1, j + 1), -coefficient),
            ((i - 2, j + 2), -coefficient),
        )
        for monomial, addition in replacements:
            cur[monomial] = cur.get(monomial, Fraction(0)) + addition
        cur = poly_clean(cur)
    return cur


def constant_multiple_and_remainder(poly, target):
    """For normal forms, write poly = factor * target + remainder."""
    if not target:
        raise ValueError("target polynomial must be nonzero")
    first_monomial = sorted(target)[0]
    factor = poly.get(first_monomial, Fraction(0)) / target[first_monomial]
    remainder = poly_sub(poly, poly_scale(target, factor))
    return factor, remainder


def frac_to_json(value):
    value = Fraction(value)
    if value.denominator == 1:
        return int(value.numerator)
    return "{}/{}".format(value.numerator, value.denominator)


def frac_to_str(value):
    return str(frac_to_json(value))


def monomial_to_str(monomial):
    i, j = monomial
    if i == 0 and j == 0:
        return "1"
    parts = []
    if i == 1:
        parts.append("a")
    elif i > 1:
        parts.append("a^{}".format(i))
    if j == 1:
        parts.append("b")
    elif j > 1:
        parts.append("b^{}".format(j))
    return "*".join(parts)


def poly_to_str(p):
    if not p:
        return "0"
    items = sorted(
        p.items(),
        key=lambda item: (
            -(item[0][0] + item[0][1]),
            -item[0][0],
            item[0][1],
        ),
    )
    parts = []
    for index, (monomial, coefficient) in enumerate(items):
        coefficient = Fraction(coefficient)
        is_negative = coefficient < 0
        magnitude = -coefficient if is_negative else coefficient
        monomial_str = monomial_to_str(monomial)
        if monomial_str == "1":
            body = frac_to_str(magnitude)
        elif magnitude == 1:
            body = monomial_str
        else:
            body = "{}*{}".format(frac_to_str(magnitude), monomial_str)
        if index == 0:
            parts.append(("-" if is_negative else "") + body)
        else:
            parts.append(" {} {}".format("-" if is_negative else "+", body))
    return "".join(parts)


def poly_to_normal_dict(p):
    items = sorted(p.items(), key=lambda item: (item[0][0], item[0][1]))
    return {
        monomial_to_str(monomial): frac_to_json(coefficient)
        for monomial, coefficient in items
    }


def polynomial_verification():
    a = {(1, 0): Fraction(1)}
    b = {(0, 1): Fraction(1)}

    a2 = poly_mul(a, a)
    b2 = poly_mul(b, b)
    a_minus_b = poly_sub(a, b)
    a_minus_b_sq = poly_mul(a_minus_b, a_minus_b)

    # 4*a*x = a^2 + 3  and  6*(a-b)*x = (a-b)^2 + 6
    coeff1 = poly_scale(a, 4)
    rhs1 = poly_add(a2, poly_const(3))
    coeff2 = poly_scale(a_minus_b, 6)
    rhs2 = poly_add(a_minus_b_sq, poly_const(6))

    # Eliminate x: coeff2*rhs1 - coeff1*rhs2 = 0.
    eliminant = poly_sub(poly_mul(coeff2, rhs1), poly_mul(coeff1, rhs2))
    reduced = reduce_mod_conic(eliminant)

    # Target b*(3 + a*b) = 3*b + a*b^2, already in normal form.
    target = poly_add(poly_scale(b, 3), poly_mul(a, b2))
    target_reduced = reduce_mod_conic(target)

    factor, remainder = constant_multiple_and_remainder(reduced, target_reduced)
    is_valid = bool(factor != 0 and not remainder)
    expected_factor_ok = bool(factor == Fraction(-6))

    # Mutation: change the constant +6 in the second equation to +5.
    rhs2_mutated = poly_add(a_minus_b_sq, poly_const(5))
    eliminant_mutated = poly_sub(
        poly_mul(coeff2, rhs1),
        poly_mul(coeff1, rhs2_mutated),
    )
    reduced_mutated = reduce_mod_conic(eliminant_mutated)
    factor_mutated, remainder_mutated = constant_multiple_and_remainder(
        reduced_mutated,
        target_reduced,
    )
    mutated_is_valid = bool(factor_mutated != 0 and not remainder_mutated)
    mutation_detected = bool(is_valid and not mutated_is_valid)

    identity = "{} = ({})*b*(3+a*b)  (mod a^2+a*b+b^2-3)".format(
        poly_to_str(reduced),
        frac_to_json(factor),
    )

    return {
        "engine": (
            "stdlib-only exact bivariate polynomials over Fraction "
            "(dict monomial -> Fraction); no sympy"
        ),
        "variables": ["a", "b"],
        "equations": {
            "equation_1": "4*a*x = a^2 + 3",
            "equation_2": "6*(a-b)*x = (a-b)^2 + 6",
        },
        "elimination": {
            "combination": "6*(a-b)*(a^2+3) - 4*a*((a-b)^2+6)",
            "expanded": poly_to_str(eliminant),
            "normal_form_coefficients": poly_to_normal_dict(reduced),
            "normal_form": poly_to_str(reduced),
        },
        "reduction": {
            "relation": "a^2 + a*b + b^2 - 3 = 0",
            "rewrite_rule": "a^2 -> 3 - a*b - b^2",
            "target": "b*(3 + a*b)",
            "target_reduced": poly_to_str(target_reduced),
            "target_coefficients": poly_to_normal_dict(target_reduced),
            "factor": frac_to_json(factor),
            "factor_fraction": {
                "numerator": int(factor.numerator),
                "denominator": int(factor.denominator),
            },
            "factor_abs": frac_to_json(abs(factor)),
            "factor_if_subtraction_reversed": frac_to_json(-factor),
            "remainder": poly_to_str(remainder),
            "resta": poly_to_str(remainder),
            "remainder_coefficients": poly_to_normal_dict(remainder),
            "remainder_is_zero": bool(not remainder),
            "nonzero_constant_multiple": is_valid,
            "expected_factor": -6,
            "expected_factor_matches": expected_factor_ok,
            "identity": identity,
        },
        "mutation": {
            "description": "change constant +6 to +5 in equation 2",
            "mutated_equation_2": "6*(a-b)*x = (a-b)^2 + 5",
            "mutant_normal_form": poly_to_str(reduced_mutated),
            "mutant_factor": frac_to_json(factor_mutated),
            "mutant_remainder": poly_to_str(remainder_mutated),
            "baseline_is_valid_multiple": is_valid,
            "mutant_is_valid_multiple": mutated_is_valid,
            "detected": mutation_detected,
        },
    }


# ---------------------------------------------------------------------------
# Structural mutation checks for the canonical-form verifiers
# ---------------------------------------------------------------------------

def structural_mutation_tests(example_raw):
    result = {}

    raw_a = example_raw.get("type_a_same_sign")
    if raw_a is None:
        raw_a = example_raw.get("type_a_opposite_sign")

    baseline_a = canonical_type_a(raw_a) if raw_a is not None else None
    baseline_a_valid = baseline_a is not None
    mutant_a_valid = None
    mutant_a_triple = None

    if baseline_a_valid:
        adjacent = [
            (i, j) for i, j in combinations(range(3), 2)
            if hamming(raw_a[i], raw_a[j]) == 1
        ]
        if len(adjacent) == 1:
            i, j = adjacent[0]
            k = 3 - i - j
            p, q, r = raw_a[i], raw_a[j], raw_a[k]
            varying = [c for c in range(DIM) if p[c] != q[c]]
            if len(varying) == 1:
                d = varying[0]
                bad_r = list(r)
                bad_r[d] = p[d]  # no longer uses the omitted symbol
                mutated = list(raw_a)
                mutated[k] = tuple(bad_r)
                mutant_a_triple = tuple(mutated)
                mutant_a_valid = canonical_type_a(mutant_a_triple) is not None

    detected_a = bool(baseline_a_valid and mutant_a_valid is False)
    result["canonical_type_a"] = {
        "description": "replace omitted symbol in third word by a pair symbol",
        "baseline_valid": baseline_a_valid,
        "mutant_valid": mutant_a_valid,
        "detected": detected_a,
        "mutant_triple": (
            [list(word) for word in mutant_a_triple]
            if mutant_a_triple is not None else None
        ),
    }

    raw_b = None
    for key, value in example_raw.items():
        if key.startswith("type_b_"):
            raw_b = value
            break

    baseline_b = canonical_type_b(raw_b) if raw_b is not None else None
    baseline_b_valid = baseline_b is not None
    mutant_b_valid = None
    mutant_b_triple = None

    if baseline_b_valid:
        rows = [list(row) for row in sorted(raw_b)]
        rows[2][1] = rows[1][1]  # destroys pairwise distance 3
        mutant_b_triple = tuple(tuple(row) for row in rows)
        mutant_b_valid = canonical_type_b(mutant_b_triple) is not None

    detected_b = bool(baseline_b_valid and mutant_b_valid is False)
    result["canonical_type_b"] = {
        "description": "make two sorted rows agree in one coordinate",
        "baseline_valid": baseline_b_valid,
        "mutant_valid": mutant_b_valid,
        "detected": detected_b,
        "mutant_triple": (
            [list(word) for word in mutant_b_triple]
            if mutant_b_triple is not None else None
        ),
    }

    return result


# ---------------------------------------------------------------------------
# Report assembly and CLI
# ---------------------------------------------------------------------------

def run_checks():
    geometry = check_geometry()
    triples = analyze_triples()
    polynomial = polynomial_verification()
    mutations = structural_mutation_tests(triples["example_raw"])

    class_counts = triples["class_counts"]
    type_a_same = int(class_counts.get("type_a_same_sign", 0))
    type_a_opposite = int(class_counts.get("type_a_opposite_sign", 0))
    type_a_total = type_a_same + type_a_opposite
    type_b_total = sum(
        int(count) for key, count in class_counts.items()
        if key.startswith("type_b_")
    )
    total_classified = sum(int(count) for count in class_counts.values())

    pattern_order = ("+++", "++-", "+-+", "+--")
    type_b_patterns_ok = (
        all(
            int(triples["type_b_pattern_counts"].get(pattern, 0)) == 9
            for pattern in pattern_order
        )
        and sum(int(v) for v in triples["type_b_pattern_counts"].values()) == 36
    )
    profile_expected = (
        int(triples["profile_counts"].get((1, 3, 3), 0)) == 324
        and int(triples["profile_counts"].get((3, 3, 3), 0)) == 36
        and sum(int(v) for v in triples["profile_counts"].values()) == 360
    )

    pair_distance_counts = geometry["pair_distance_counts"]
    common_hist = geometry["d2_common_hist"]

    poly_reduction = polynomial["reduction"]
    poly_mutation = polynomial["mutation"]

    controls = {
        "universe_has_27_words": len(VERTICES) == 27,
        "enumerated_2925_unordered_triples": triples["total"] == 2925,
        "pair_distances_81_162_108": (
            dict(pair_distance_counts) == {1: 81, 2: 162, 3: 108}
        ),
        "distance_two_pairs_have_two_common_neighbors": (
            int(pair_distance_counts.get(2, 0)) == 162
            and dict(common_hist) == {2: 162}
            and geometry["d2_bad_count"] == 0
            and triples["d2_pair_checks"] == 162 * 25
            and triples["d2_pair_bad_count"] == 0
        ),
        "coordinate_lines_27_valid": bool(geometry["lines_ok"]),
        "filter_and_survivor_accounting": (
            triples["discard_d2"] == 2538
            and triples["discard_line"] == 27
            and triples["survivors"] == 360
            and triples["discard_d2"] + triples["discard_line"] + triples["survivors"]
            == triples["total"] == 2925
        ),
        "survivor_distance_profiles_324_and_36": bool(profile_expected),
        "type_a_canonical_and_sign_split_162_162": (
            type_a_same == 162
            and type_a_opposite == 162
            and type_a_total == 324
        ),
        "type_b_canonical_and_cyclic_patterns_9_each": (
            type_b_total == 36 and type_b_patterns_ok
        ),
        "all_survivors_classified_without_canonical_failure": (
            len(triples["canonical_failures"]) == 0
            and total_classified == triples["survivors"]
        ),
        "polynomial_exact_factor_minus_6_zero_remainder": bool(
            poly_reduction["nonzero_constant_multiple"]
            and poly_reduction["remainder_is_zero"]
            and poly_reduction["expected_factor_matches"]
        ),
        "mutation_polynomial_detected": bool(poly_mutation["detected"]),
        "mutation_canonical_type_a_detected": bool(
            mutations["canonical_type_a"]["detected"]
        ),
        "mutation_canonical_type_b_detected": bool(
            mutations["canonical_type_b"]["detected"]
        ),
    }
    controls["mutation_detected"] = bool(
        controls["mutation_polynomial_detected"]
        and controls["mutation_canonical_type_a_detected"]
        and controls["mutation_canonical_type_b_detected"]
    )

    ok = all(bool(value) for value in controls.values())
    failed_controls = [name for name, value in controls.items() if not value]

    examples = {}
    for key, raw in triples["example_raw"].items():
        examples[key] = {
            "original_triple": [list(word) for word in raw],
            "canonical_info": triples["example_infos"][key],
        }

    results = {
        "universe": {
            "word_count": len(VERTICES),
            "total_unordered_triples": triples["total"],
            "expected_total": 2925,
        },
        "geometry_controls": {
            "pairs_by_hamming_distance": {
                str(distance): int(count)
                for distance, count in sorted(pair_distance_counts.items())
            },
            "distance_two_pair_count": int(pair_distance_counts.get(2, 0)),
            "distance_two_common_neighbor_histogram": {
                str(count): int(frequency)
                for count, frequency in sorted(common_hist.items())
            },
            "distance_two_common_neighbor_bad_count": geometry["d2_bad_count"],
            "distance_two_common_neighbor_bad_samples": geometry["d2_bad_samples"],
            "coordinate_line_count": len(COORDINATE_LINE_SETS),
            "coordinate_lines_valid": bool(geometry["lines_ok"]),
        },
        "filters": {
            "discarded_distance_two_pair": triples["discard_d2"],
            "discarded_coordinate_line": triples["discard_line"],
            "survivors": triples["survivors"],
            "distance_two_pair_incidences_checked": triples["d2_pair_checks"],
            "distance_two_pair_bad_incidence_count": triples["d2_pair_bad_count"],
            "distance_two_pair_bad_incidence_samples": triples["d2_pair_bad_samples"],
            "survivor_distance_profiles": {
                ",".join(str(x) for x in profile): int(count)
                for profile, count in sorted(triples["profile_counts"].items())
            },
        },
        "classification": {
            "type_a": {
                "total": type_a_total,
                "same_cyclic_sign": type_a_same,
                "opposite_cyclic_sign": type_a_opposite,
                "canonical_description": (
                    "unique adjacent pair in first coordinate; third word uses "
                    "omitted symbol there and changes the other two letters; "
                    "split by equality of the two cyclic signs"
                ),
            },
            "type_b": {
                "total": type_b_total,
                "by_cyclic_pattern": {
                    pattern: int(triples["type_b_pattern_counts"].get(pattern, 0))
                    for pattern in pattern_order
                },
                "by_plus_count": {
                    str(int(plus_count)): int(count)
                    for plus_count, count in sorted(
                        triples["type_b_plus_counts"].items()
                    )
                },
                "canonical_description": (
                    "all pairwise distances 3; sort rows by first coordinate; "
                    "cyclic sign of the three column permutations"
                ),
            },
            "all_leaf_classes": {
                str(key): int(count)
                for key, count in sorted(class_counts.items())
            },
            "canonical_failure_count": len(triples["canonical_failures"]),
            "canonical_failure_samples": triples["canonical_failures"][:5],
        },
        "polynomial": polynomial,
        "mutations": mutations,
        "examples": examples,
        "failed_controls": failed_controls,
    }

    return {
        "ok": bool(ok),
        "controls": controls,
        "results": results,
        "controles": controls,
        "resultados": results,
    }


def main():
    try:
        payload = run_checks()
    except Exception as exc:  # noqa: BLE001 - report any failure as JSON
        controls = {"no_unhandled_exception": False}
        results = {"error": "{}: {}".format(type(exc).__name__, exc)}
        payload = {
            "ok": False,
            "controls": controls,
            "results": results,
            "controles": controls,
            "resultados": results,
        }
        sys.stdout.write(json.dumps(payload, ensure_ascii=True, indent=2) + "\n")
        return 1

    sys.stdout.write(json.dumps(payload, ensure_ascii=True, indent=2) + "\n")
    return 0 if payload.get("ok") is True else 1


if __name__ == "__main__":
    sys.exit(main())
