#!/usr/bin/env python3
"""Exact rational verification for the Petersen KG(5,2) certificate.

Standard library only. No input, no file access, no network access.
Prints a single JSON summary to stdout.
"""

import json
from collections import Counter
from fractions import Fraction


# ---------------------------------------------------------------------------
# KG(5,2): vertices are the ten 2-subsets of {0,1,2,3,4}
# ---------------------------------------------------------------------------

PAIRS = []
PAIR_MASKS = []
for a in range(5):
    for b in range(a + 1, 5):
        PAIRS.append((a, b))
        PAIR_MASKS.append((1 << a) | (1 << b))

N = len(PAIRS)
ALL_VERTICES = (1 << N) - 1
ALL_LETTERS = (1 << 5) - 1


def popcount(x):
    return bin(x).count("1")


def vertices_of(mask):
    return [i for i in range(N) if (mask >> i) & 1]


def vlabel(v):
    return "%d%d" % PAIRS[v]


EDGES = []
ADJ = [0] * N
for u in range(N):
    for v in range(u + 1, N):
        if (PAIR_MASKS[u] & PAIR_MASKS[v]) == 0:
            EDGES.append((u, v))
            ADJ[u] |= 1 << v
            ADJ[v] |= 1 << u

EDGE_SET = set(EDGES)
DEGREES = sorted(set(popcount(ADJ[v]) for v in range(N)))


# ---------------------------------------------------------------------------
# 1. All nontrivial cuts have size at least 3
# ---------------------------------------------------------------------------

min_cut = 10 ** 9
min_cut_count = 0
min_cut_both_at_least_2 = 10 ** 9

for mask in range(1, ALL_VERTICES):
    side_size = popcount(mask)
    cut_size = 0
    for u, v in EDGES:
        if ((mask >> u) & 1) != ((mask >> v) & 1):
            cut_size += 1
    if cut_size < min_cut:
        min_cut = cut_size
        min_cut_count = 1
    elif cut_size == min_cut:
        min_cut_count += 1
    if 2 <= side_size <= N - 2 and cut_size < min_cut_both_at_least_2:
        min_cut_both_at_least_2 = cut_size

cuts_ok = (min_cut >= 3)


# ---------------------------------------------------------------------------
# 2. Every two distinct nonadjacent vertices have a common neighbor
# ---------------------------------------------------------------------------

nonadjacent_pairs = 0
common_min = 10 ** 9
common_max = -1
common_ok = True

for u in range(N):
    for v in range(u + 1, N):
        if ((ADJ[u] >> v) & 1) == 0:
            nonadjacent_pairs += 1
            c = popcount(ADJ[u] & ADJ[v])
            if c < common_min:
                common_min = c
            if c > common_max:
                common_max = c
            if c < 1:
                common_ok = False

common_ok = common_ok and (nonadjacent_pairs == 30)


# ---------------------------------------------------------------------------
# 3. Independent sets of size >= 3 are stars or triangular triples
# ---------------------------------------------------------------------------

def is_independent_mask(mask):
    tmp = mask
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        if ADJ[u] & mask:
            return False
        tmp ^= lsb
    return True


def classify_independent_vertices(verts):
    common_letters = ALL_LETTERS
    union_letters = 0
    for v in verts:
        common_letters &= PAIR_MASKS[v]
        union_letters |= PAIR_MASKS[v]
    if common_letters != 0:
        return "star"
    if len(verts) == 3 and popcount(union_letters) == 3:
        contained = []
        for w in range(N):
            if (PAIR_MASKS[w] & union_letters) == PAIR_MASKS[w]:
                contained.append(w)
        if set(verts) == set(contained):
            return "triangle"
    return "other"


independent_masks = []
independent_counts = Counter()
max_independent_size = 0

for mask in range(1, ALL_VERTICES + 1):
    if is_independent_mask(mask):
        independent_masks.append(mask)
        verts = vertices_of(mask)
        size = len(verts)
        if size > max_independent_size:
            max_independent_size = size
        if size >= 3:
            typ = classify_independent_vertices(verts)
            independent_counts["size%d_%s" % (size, typ)] += 1

expected_independent_counts = {
    "size3_star": 20,
    "size3_triangle": 10,
    "size4_star": 5,
}
independent_ok = (dict(independent_counts) == expected_independent_counts)


# ---------------------------------------------------------------------------
# 4. Intersections of hitting families for intersecting families
# ---------------------------------------------------------------------------

HIT = [0] * N
for a in range(N):
    bits = 0
    for p in range(N):
        if (PAIR_MASKS[a] & PAIR_MASKS[p]) != 0:
            bits |= 1 << p
    HIT[a] = bits

hit_single_ok = all(popcount(HIT[a]) == 7 for a in range(N))
hit_stats = {}

for mask in independent_masks:
    verts = vertices_of(mask)
    size = len(verts)
    h = ALL_VERTICES
    for a in verts:
        h &= HIT[a]
    h_size = popcount(h)
    contains_family = ((h & mask) == mask)

    if size == 1:
        key = "size1"
        expected_h = 7
    elif size == 2:
        key = "size2_distinct"
        expected_h = 5
    elif size == 3 and classify_independent_vertices(verts) == "star":
        key = "size3_star"
        expected_h = 4
    elif size == 3 and classify_independent_vertices(verts) == "triangle":
        key = "size3_triangle"
        expected_h = 3
    elif size == 4 and classify_independent_vertices(verts) == "star":
        key = "size4_star"
        expected_h = 4
    else:
        key = "other"
        expected_h = None

    entry = hit_stats.setdefault(key, {
        "count": 0,
        "hit_sizes": set(),
        "contains_family_all": True,
        "size_matches_all": True,
    })
    entry["count"] += 1
    entry["hit_sizes"].add(h_size)
    if not contains_family:
        entry["contains_family_all"] = False
    if expected_h is None or h_size != expected_h:
        entry["size_matches_all"] = False

hit_expected = {
    "size1": (10, 7),
    "size2_distinct": (30, 5),
    "size3_star": (20, 4),
    "size3_triangle": (10, 3),
    "size4_star": (5, 4),
}

hit_ok = hit_single_ok
for key, (expected_count, expected_size) in hit_expected.items():
    entry = hit_stats.get(key)
    if entry is None:
        hit_ok = False
        continue
    if entry["count"] != expected_count:
        hit_ok = False
    if entry["hit_sizes"] != {expected_size}:
        hit_ok = False
    if not entry["size_matches_all"]:
        hit_ok = False
    if not entry["contains_family_all"]:
        hit_ok = False
if "other" in hit_stats:
    hit_ok = False


# ---------------------------------------------------------------------------
# 5. Letter matchings: pairs avoiding i induce 3 disjoint edges
# ---------------------------------------------------------------------------

avoid_sets = []
avoid_lookup = []
matchings = []
per_letter_matching_ok = []

for letter in range(5):
    avoid = [v for v in range(N) if ((PAIR_MASKS[v] >> letter) & 1) == 0]
    avoid_set = set(avoid)
    induced = [(u, v) for (u, v) in EDGES if u in avoid_set and v in avoid_set]
    deg = {v: 0 for v in avoid}
    for u, v in induced:
        deg[u] += 1
        deg[v] += 1
    ok = (
        len(avoid) == 6
        and len(induced) == 3
        and all(deg[v] == 1 for v in avoid)
    )
    avoid_sets.append(avoid)
    avoid_lookup.append(avoid_set)
    matchings.append(induced)
    per_letter_matching_ok.append(ok)


def structure_check(ms):
    ok = True
    if len(ms) != 5:
        return False
    for letter in range(5):
        es = ms[letter]
        if len(es) != 3:
            ok = False
        deg = Counter()
        cover = set()
        for e in es:
            if len(e) != 2:
                ok = False
                continue
            u, v = e
            if u == v:
                ok = False
            if u < 0 or u >= N or v < 0 or v >= N:
                ok = False
                continue
            eu, ev = (u, v) if u < v else (v, u)
            if (eu, ev) not in EDGE_SET:
                ok = False
            if u not in avoid_lookup[letter] or v not in avoid_lookup[letter]:
                ok = False
            deg[u] += 1
            deg[v] += 1
            cover.add(u)
            cover.add(v)
        if cover != avoid_lookup[letter]:
            ok = False
        if len(deg) != 6:
            ok = False
        for v in avoid_lookup[letter]:
            if deg.get(v, 0) != 1:
                ok = False
    mult = Counter()
    for es in ms:
        for e in es:
            u, v = e
            eu, ev = (u, v) if u < v else (v, u)
            mult[(eu, ev)] += 1
    if set(mult.keys()) != EDGE_SET:
        ok = False
    for e in EDGES:
        if mult.get(e, 0) != 1:
            ok = False
    if len(mult) != len(EDGE_SET):
        ok = False
    return ok


base_structure_ok = structure_check(matchings) and all(per_letter_matching_ok)

edge_multiplicity = Counter()
for es in matchings:
    for e in es:
        edge_multiplicity[e] += 1

each_edge_once = (
    set(edge_multiplicity.keys()) == EDGE_SET
    and len(edge_multiplicity) == len(EDGES)
    and all(edge_multiplicity[e] == 1 for e in EDGES)
)

max_pair_edge_multiplicity = (
    max(edge_multiplicity.values()) if edge_multiplicity else 0
)

class_occurrences = [
    sum(1 for letter in range(5) if v in avoid_lookup[letter])
    for v in range(N)
]
max_class_occurrence = max(class_occurrences)

max_pair_cooccurrence = 0
for u in range(N):
    for v in range(u + 1, N):
        c = 0
        for letter in range(5):
            if u in avoid_lookup[letter] and v in avoid_lookup[letter]:
                c += 1
        if c > max_pair_cooccurrence:
            max_pair_cooccurrence = c

at_most_3_ok = (
    max_pair_edge_multiplicity <= 3
    and max_class_occurrence <= 3
    and max_pair_cooccurrence <= 3
)

matchings_ok = (
    base_structure_ok
    and each_edge_once
    and at_most_3_ok
)


# ---------------------------------------------------------------------------
# 6. Exact rational mass identity and mean cost for the 1024 assignments
# ---------------------------------------------------------------------------

LOW = Fraction(49, 500)       # 0.098
HIGH = Fraction(51, 500)      # 0.102
TENTH = Fraction(1, 10)
HALF = Fraction(1, 2)
COST_LIMIT = Fraction(1, 50)  # 0.02

ASSIGNMENTS = []
for mask in range(1 << N):
    masses = [HIGH if ((mask >> v) & 1) else LOW for v in range(N)]
    total = Fraction(0)
    for x in masses:
        total += x
    ASSIGNMENTS.append((mask, masses, total))


def scan_identity(choice, matchings_used):
    cases = 0
    identity_failures = 0
    half_failures = 0
    max_abs_identity_error = Fraction(0)
    sum_one_assignments = 0
    mean_failures = 0
    max_mean = None
    min_mean = None
    max_mean_mask = None
    total_mean = Fraction(0)
    first_failure = None

    for mask, masses, total in ASSIGNMENTS:
        costs = []
        for letter in range(5):
            es = matchings_used[letter]

            six_sum = Fraction(0)
            for v in avoid_sets[letter]:
                six_sum += masses[v]

            r = six_sum - HALF
            z = r - TENTH

            q_value = Fraction(0)
            l_value = Fraction(0)
            for u, v in es:
                du = masses[u] - TENTH
                dv = masses[v] - TENTH
                q_value += du * dv
                diff = masses[u] - masses[v]
                if diff < 0:
                    diff = -diff
                l_value += diff

            formula = (
                COST_LIMIT
                - z / 60
                + q_value
                - (z * z) / 6
                - (r * l_value) / 6
            )

            direct_cost = Fraction(0)
            remaining_sum = Fraction(0)
            third = r / 3

            for u, v in es:
                mu = masses[u]
                mv = masses[v]
                if choice == "smaller":
                    take_u = (mu <= mv)
                else:
                    take_u = (mu >= mv)

                if take_u:
                    new_u = mu - third
                    new_v = mv
                else:
                    new_u = mu
                    new_v = mv - third

                direct_cost += new_u * new_v
                remaining_sum += new_u + new_v

            cases += 1

            if remaining_sum != HALF:
                half_failures += 1

            err = direct_cost - formula
            if err != 0:
                identity_failures += 1
                if first_failure is None:
                    first_failure = {
                        "assignment_mask": mask,
                        "letter": letter,
                        "direct_cost": str(direct_cost),
                        "formula_cost": str(formula),
                        "remaining_sum": str(remaining_sum),
                    }
            aerr = abs(err)
            if aerr > max_abs_identity_error:
                max_abs_identity_error = aerr

            costs.append(direct_cost)

        if total == 1:
            sum_one_assignments += 1
            mean_cost = sum(costs, Fraction(0)) / 5
            total_mean += mean_cost
            if max_mean is None or mean_cost > max_mean:
                max_mean = mean_cost
                max_mean_mask = mask
            if min_mean is None or mean_cost < min_mean:
                min_mean = mean_cost
            if mean_cost > COST_LIMIT:
                mean_failures += 1

    average_mean = (total_mean / sum_one_assignments) if sum_one_assignments else None

    return {
        "cases": cases,
        "identity_failures": identity_failures,
        "half_unit_failures": half_failures,
        "max_abs_identity_error": max_abs_identity_error,
        "sum_one_assignments": sum_one_assignments,
        "sum_one_mean_failures": mean_failures,
        "max_mean_cost_when_sum_one": max_mean,
        "min_mean_cost_when_sum_one": min_mean,
        "average_mean_cost_when_sum_one": average_mean,
        "max_mean_assignment_mask": max_mean_mask,
        "first_identity_failure": first_failure,
    }


primary_scan = scan_identity("smaller", matchings)
mass_ok = (
    primary_scan["cases"] == 5120
    and primary_scan["identity_failures"] == 0
    and primary_scan["half_unit_failures"] == 0
    and primary_scan["max_abs_identity_error"] == 0
    and primary_scan["sum_one_assignments"] == 252
    and primary_scan["sum_one_mean_failures"] == 0
    and primary_scan["max_mean_cost_when_sum_one"] is not None
    and primary_scan["max_mean_cost_when_sum_one"] <= COST_LIMIT
)


# ---------------------------------------------------------------------------
# 7. Negative controls
# ---------------------------------------------------------------------------

# Control A: alter one edge of the letter-0 matching.
altered_matchings = [[e for e in es] for es in matchings]
old_edge = altered_matchings[0][0]
u0, v0 = old_edge
w = 0
while w == u0 or w == v0:
    w += 1
new_edge = (u0, w) if u0 < w else (w, u0)
altered_matchings[0][0] = new_edge

altered_structure_ok = structure_check(altered_matchings)
altered_scan = scan_identity("smaller", altered_matchings)
altered_edge_detected = (
    (not altered_structure_ok)
    and (
        altered_scan["identity_failures"] > 0
        or altered_scan["half_unit_failures"] > 0
    )
)

# Control B: suppress r/3 from the larger endpoint instead of the smaller.
larger_scan = scan_identity("larger", matchings)
larger_choice_detected = (
    larger_scan["identity_failures"] > 0
    and larger_scan["sum_one_mean_failures"] > 0
    and larger_scan["max_mean_cost_when_sum_one"] is not None
    and larger_scan["max_mean_cost_when_sum_one"] > COST_LIMIT
)


# ---------------------------------------------------------------------------
# JSON summary
# ---------------------------------------------------------------------------

def clean(obj):
    if isinstance(obj, Fraction):
        return str(obj)
    if isinstance(obj, set):
        return sorted(clean(x) for x in obj)
    if isinstance(obj, dict):
        return {str(k): clean(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [clean(x) for x in obj]
    return obj


all_passed = bool(
    cuts_ok
    and common_ok
    and independent_ok
    and hit_ok
    and matchings_ok
    and mass_ok
    and altered_edge_detected
    and larger_choice_detected
)

result = {
    "graph": {
        "name": "KG(5,2) Petersen",
        "vertices": N,
        "edges": len(EDGES),
        "degrees": DEGREES,
        "vertex_labels": [vlabel(v) for v in range(N)],
    },
    "checks": {
        "nontrivial_cuts": {
            "subsets_checked": (1 << N) - 2,
            "min_cut": min_cut,
            "min_cut_subsets": min_cut_count,
            "min_cut_both_sides_at_least_2": min_cut_both_at_least_2,
            "passed": cuts_ok,
        },
        "common_neighbors": {
            "nonadjacent_pairs_checked": nonadjacent_pairs,
            "min_common_neighbors": common_min,
            "max_common_neighbors": common_max,
            "passed": common_ok,
        },
        "independent_sets": {
            "counts": dict(independent_counts),
            "max_independent_size": max_independent_size,
            "passed": independent_ok,
        },
        "hitting_family_intersections": {
            "single_hit_family_size": 7,
            "single_hit_family_ok": hit_single_ok,
            "groups": hit_stats,
            "passed": hit_ok,
        },
        "letter_matchings": {
            "per_letter_ok": per_letter_matching_ok,
            "per_letter_edges": [
                [[u, v] for (u, v) in matchings[letter]]
                for letter in range(5)
            ],
            "each_petersen_edge_once": each_edge_once,
            "total_matching_edge_slots": sum(len(es) for es in matchings),
            "class_occurrences_in_avoiding_sets": class_occurrences,
            "max_class_occurrence": max_class_occurrence,
            "max_pair_cooccurrence_in_avoiding_sets": max_pair_cooccurrence,
            "max_pair_edge_multiplicity": max_pair_edge_multiplicity,
            "at_most_3_condition": at_most_3_ok,
            "passed": matchings_ok,
        },
        "mass_identity_and_mean": {
            "allowed_masses": [str(LOW), str(HIGH)],
            "assignments": len(ASSIGNMENTS),
            "cases": primary_scan["cases"],
            "identity_failures": primary_scan["identity_failures"],
            "half_unit_failures": primary_scan["half_unit_failures"],
            "max_abs_identity_error": primary_scan["max_abs_identity_error"],
            "sum_one_assignments": primary_scan["sum_one_assignments"],
            "mean_threshold_when_sum_one": COST_LIMIT,
            "sum_one_mean_failures": primary_scan["sum_one_mean_failures"],
            "max_mean_cost_when_sum_one": primary_scan["max_mean_cost_when_sum_one"],
            "min_mean_cost_when_sum_one": primary_scan["min_mean_cost_when_sum_one"],
            "average_mean_cost_when_sum_one": primary_scan["average_mean_cost_when_sum_one"],
            "max_mean_assignment_mask": primary_scan["max_mean_assignment_mask"],
            "passed": mass_ok,
        },
        "negative_controls": {
            "altered_edge": {
                "letter": 0,
                "old_edge": list(old_edge),
                "new_edge": list(new_edge),
                "structural_validator_rejects": not altered_structure_ok,
                "identity_failures_detected": altered_scan["identity_failures"],
                "half_unit_failures_detected": altered_scan["half_unit_failures"],
                "first_identity_failure": altered_scan["first_identity_failure"],
                "passed": altered_edge_detected,
            },
            "larger_choice_instead_of_smaller": {
                "identity_failures_detected": larger_scan["identity_failures"],
                "half_unit_failures_detected": larger_scan["half_unit_failures"],
                "sum_one_mean_failures_detected": larger_scan["sum_one_mean_failures"],
                "max_mean_cost_when_sum_one": larger_scan["max_mean_cost_when_sum_one"],
                "exceeds_threshold": (
                    larger_scan["max_mean_cost_when_sum_one"] is not None
                    and larger_scan["max_mean_cost_when_sum_one"] > COST_LIMIT
                ),
                "passed": larger_choice_detected,
            },
        },
    },
    "all_passed": all_passed,
}

print(json.dumps(clean(result), indent=2, sort_keys=True))
