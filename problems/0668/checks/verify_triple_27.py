#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verify27.py

Certificado exacto en K = Q(sqrt(11), sqrt(3), i) para
  v = (5 + i*sqrt(11))/6,  t = sqrt(3)*(1-v),
  D = {0, (sqrt(3)+i)/2, (sqrt(3)-i)/2},
  T_sigma = {0, 1, (1 + sigma*i*sqrt(3))/2},
  X_sigma = D + v*D + t*T_sigma  (27 puntos),
  P = sqrt(3).

Solo usa la biblioteca estandar de Python. No ejecuta nada externo.
Salida: un unico objeto JSON por stdout.
"""

import json
import math
import sys
import time
import traceback
from collections import Counter
from fractions import Fraction
from itertools import combinations

# ---------------------------------------------------------------------------
# F = Q(sqrt(11), sqrt(3)), base (1, sqrt(11), sqrt(3), sqrt(33))
# ---------------------------------------------------------------------------

F0 = Fraction(0)
F1 = Fraction(1)
ZERO_F = (F0, F0, F0, F0)
ONE_F = (F1, F0, F0, F0)
BASIS_NAMES = ("1", "sqrt(11)", "sqrt(3)", "sqrt(33)")


def f_make(x0=0, x1=0, x2=0, x3=0):
    return (Fraction(x0), Fraction(x1), Fraction(x2), Fraction(x3))


def f_int(n):
    return (Fraction(n), F0, F0, F0)


def f_scalar(q):
    q = Fraction(q)
    return (q, F0, F0, F0)


def f_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def f_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def f_neg(x):
    return (-x[0], -x[1], -x[2], -x[3])


def f_scale(x, s):
    s = Fraction(s)
    return (x[0] * s, x[1] * s, x[2] * s, x[3] * s)


def f_mul(x, y):
    # (x0 + x1*a + x2*r + x3*a*r)*(y0 + y1*a + y2*r + y3*a*r)
    # a^2 = 11, r^2 = 3, (a*r)^2 = 33
    x0, x1, x2, x3 = x
    y0, y1, y2, y3 = y
    return (
        x0 * y0 + 11 * x1 * y1 + 3 * x2 * y2 + 33 * x3 * y3,
        x0 * y1 + x1 * y0 + 3 * (x2 * y3 + x3 * y2),
        x0 * y2 + x2 * y0 + 11 * (x1 * y3 + x3 * y1),
        x0 * y3 + x3 * y0 + x1 * y2 + x2 * y1,
    )


def f_inv(x):
    if x == ZERO_F:
        raise ZeroDivisionError("inverse of zero in F")
    x0, x1, x2, x3 = x
    # conjugates under sqrt(11)->-, sqrt(3)->-, sqrt(33)->-
    ca = (x0, -x1, x2, -x3)
    cr = (x0, x1, -x2, -x3)
    car = (x0, -x1, -x2, x3)
    p = f_mul(f_mul(ca, cr), car)
    n = f_mul(x, p)
    if n[1] != 0 or n[2] != 0 or n[3] != 0:
        raise ArithmeticError("non-rational field norm in F")
    if n[0] == 0:
        raise ZeroDivisionError("zero norm in F")
    return f_scale(p, Fraction(1, 1) / n[0])


def f_float(x):
    return (
        float(x[0])
        + float(x[1]) * math.sqrt(11.0)
        + float(x[2]) * math.sqrt(3.0)
        + float(x[3]) * math.sqrt(33.0)
    )


def frac_str(q):
    q = Fraction(q)
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}/{q.denominator}"


def f_expr(x):
    terms = []
    for c, name in zip(x, BASIS_NAMES):
        if c == 0:
            continue
        neg = c < 0
        ac = -c if neg else c
        if name == "1":
            mag = frac_str(ac)
        else:
            mag = name if ac == 1 else f"{frac_str(ac)}*{name}"
        terms.append(("-" if neg else "+", mag))
    if not terms:
        return "0"
    sign0, mag0 = terms[0]
    out = ("-" if sign0 == "-" else "") + mag0
    for sign, mag in terms[1:]:
        out += " " + sign + " " + mag
    return out


def f_json(x):
    return {
        "exact": f_expr(x),
        "basis": {
            BASIS_NAMES[i]: frac_str(x[i])
            for i in range(4)
            if x[i] != 0
        },
        "approx": f_float(x),
    }


# ---------------------------------------------------------------------------
# K = F(i)
# ---------------------------------------------------------------------------

class Num:
    __slots__ = ("re", "im")

    def __init__(self, re, im):
        self.re = re
        self.im = im

    def __add__(self, other):
        if isinstance(other, Num):
            return Num(f_add(self.re, other.re), f_add(self.im, other.im))
        q = Fraction(other)
        return Num(f_add(self.re, f_scalar(q)), self.im)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        if isinstance(other, Num):
            return Num(f_sub(self.re, other.re), f_sub(self.im, other.im))
        q = Fraction(other)
        return Num(f_sub(self.re, f_scalar(q)), self.im)

    def __rsub__(self, other):
        q = Fraction(other)
        return Num(f_sub(f_scalar(q), self.re), f_neg(self.im))

    def __neg__(self):
        return Num(f_neg(self.re), f_neg(self.im))

    def __mul__(self, other):
        if isinstance(other, Num):
            re = f_sub(f_mul(self.re, other.re), f_mul(self.im, other.im))
            im = f_add(f_mul(self.re, other.im), f_mul(self.im, other.re))
            return Num(re, im)
        q = Fraction(other)
        return Num(f_scale(self.re, q), f_scale(self.im, q))

    def __rmul__(self, other):
        return self.__mul__(other)

    def __truediv__(self, other):
        if isinstance(other, Num):
            return self * other.inv()
        q = Fraction(other)
        if q == 0:
            raise ZeroDivisionError("division by zero")
        return self * (Fraction(1, 1) / q)

    def conjugate(self):
        return Num(self.re, f_neg(self.im))

    def norm2(self):
        return f_add(f_mul(self.re, self.re), f_mul(self.im, self.im))

    def inv(self):
        n = self.norm2()
        if n == ZERO_F:
            raise ZeroDivisionError("inverse of zero in K")
        ni = f_inv(n)
        return Num(f_mul(self.re, ni), f_mul(f_neg(self.im), ni))

    def __eq__(self, other):
        return isinstance(other, Num) and self.re == other.re and self.im == other.im

    def __hash__(self):
        return hash((self.re, self.im))

    def __repr__(self):
        return f"({f_expr(self.re)}) + i*({f_expr(self.im)})"


def point_json(z, full=False):
    d = {
        "re_exact": f_expr(z.re),
        "im_exact": f_expr(z.im),
        "x": f_float(z.re),
        "y": f_float(z.im),
    }
    if full:
        d["re_coeffs"] = [frac_str(c) for c in z.re]
        d["im_coeffs"] = [frac_str(c) for c in z.im]
    return d


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def num_int(n):
    return Num(f_int(n), ZERO_F)


# ---------------------------------------------------------------------------
# Constantes exactas del problema
# ---------------------------------------------------------------------------

Z = Num(ZERO_F, ZERO_F)
ONE = Num(ONE_F, ZERO_F)
HALF = Num(f_scalar(Fraction(1, 2)), ZERO_F)
SQRT11 = Num(f_make(0, 1, 0, 0), ZERO_F)
SQRT3 = Num(f_make(0, 0, 1, 0), ZERO_F)
IMAG = Num(ZERO_F, f_make(1, 0, 0, 0))
IMAG_SQRT3 = IMAG * SQRT3

V = Num(f_make(Fraction(5, 6)), f_make(0, Fraction(1, 6), 0, 0))
TV = SQRT3 * (ONE - V)

D = [Z, (SQRT3 + IMAG) * HALF, (SQRT3 - IMAG) * HALF]

# zeta = exp(2*pi*i/3) = (-1 + i*sqrt(3))/2
ZETA = (IMAG_SQRT3 - ONE) * HALF

P = SQRT3


def idx_coords(idx):
    return [idx // 9, (idx // 3) % 3, idx % 3]


def circumcenter(a, b, c):
    """Circuncentro exacto de tres puntos de K^2; None si son colineales."""
    ux = f_sub(b.re, a.re)
    uy = f_sub(b.im, a.im)
    wx = f_sub(c.re, a.re)
    wy = f_sub(c.im, a.im)
    det = f_sub(f_mul(ux, wy), f_mul(wx, uy))
    if det == ZERO_F:
        return None
    bx = f_sub(b.norm2(), a.norm2())
    cx = f_sub(c.norm2(), a.norm2())
    inv_den = f_inv(f_scale(det, Fraction(2, 1)))
    # 2*(ux*x + uy*y) = bx, 2*(wx*x + wy*y) = cx
    x = f_mul(f_sub(f_mul(bx, wy), f_mul(cx, uy)), inv_den)
    y = f_mul(f_sub(f_mul(ux, cx), f_mul(wx, bx)), inv_den)
    return Num(x, y)


def all_pair_unit(points):
    return all((a - b).norm2() == ONE_F for a, b in combinations(points, 2))


def orbit_partition(points, transform):
    """Particiona un conjunto finito cerrado bajo transform (de orden 3)."""
    pset = set(points)
    remaining = set(points)
    orbits = []
    while remaining:
        start = min(remaining, key=lambda z: (z.re, z.im))
        orb = []
        cur = start
        while cur not in orb:
            orb.append(cur)
            cur = transform(cur)
            if len(orb) > 3:
                raise AssertionError("orbit longer than 3 under 120-degree rotation")
        if cur != start:
            raise AssertionError("orbit did not close at its start")
        for z in orb:
            if z not in pset:
                raise AssertionError("orbit leaves the expected set")
        for z in orb:
            if z not in remaining:
                raise AssertionError("overlapping orbits")
            remaining.remove(z)
        orbits.append(orb)
    return orbits


def count_hist(counter):
    return {str(k): int(v) for k, v in sorted(counter.items())}


# ---------------------------------------------------------------------------
# Un caso sigma
# ---------------------------------------------------------------------------

def run_case(sign):
    t_case = time.perf_counter()
    controls = []

    def ctl(kind, name, cond, detail=None):
        if not cond:
            raise AssertionError(f"{kind} control failed [{name}] detail={detail!r}")
        rec = {"kind": kind, "name": name, "passed": True}
        if detail is not None:
            rec["detail"] = detail
        controls.append(rec)

    # --- controles de cuerpo y generadores ---
    ctl("positive", "sqrt11_squared_is_11", (SQRT11 * SQRT11) == num_int(11))
    ctl("positive", "sqrt3_squared_is_3", (SQRT3 * SQRT3) == num_int(3))
    ctl(
        "positive",
        "v_and_t_have_unit_norm",
        V.norm2() == ONE_F and TV.norm2() == ONE_F,
        {"v_norm2": f_json(V.norm2()), "t_norm2": f_json(TV.norm2())},
    )
    ctl(
        "positive",
        "field_inverse_roundtrip",
        (V * V.inv()) == ONE and (SQRT11 * SQRT11.inv()) == ONE,
    )
    try:
        Z.inv()
        zero_inv_raised = False
    except ZeroDivisionError:
        zero_inv_raised = True
    ctl("negative", "zero_has_no_inverse", zero_inv_raised)

    omega = (ONE + IMAG_SQRT3 * sign) * HALF
    Ttri = [Z, ONE, omega]
    VD = [V * x for x in D]
    TD = [TV * x for x in Ttri]
    ctl(
        "positive",
        "three_factors_are_equilateral_side_1",
        all_pair_unit(D) and all_pair_unit(VD) and all_pair_unit(TD),
    )

    # --- X = D + vD + tT_sigma ---
    X = []
    for ia in range(3):
        for ib in range(3):
            for ic in range(3):
                X.append(D[ia] + VD[ib] + TD[ic])
    require(len(X) == 27, "X must have 27 indexed entries")

    X_index = {}
    collision = None
    for idx, z in enumerate(X):
        if z in X_index:
            collision = (X_index[z], idx)
            break
        X_index[z] = idx
    ctl(
        "positive",
        "X_is_injective_27",
        collision is None and len(X_index) == 27,
        {"distinct_points": len(X_index), "collision": collision},
    )
    Xset = set(X)

    # --- grafo H(3,3) ---
    edges27 = []
    deg27 = [0] * 27
    hamming_pair_counts = Counter()
    unit_by_hamming = Counter()
    for a in range(27):
        ca = idx_coords(a)
        for b in range(a + 1, 27):
            cb = idx_coords(b)
            h = sum(1 for t in range(3) if ca[t] != cb[t])
            hamming_pair_counts[h] += 1
            unit = (X[a] - X[b]).norm2() == ONE_F
            if unit:
                edges27.append([a, b])
                deg27[a] += 1
                deg27[b] += 1
                unit_by_hamming[h] += 1
            if unit != (h == 1):
                raise AssertionError(
                    f"H(3,3) adjacency mismatch for ids {a},{b}: h={h}, unit={unit}"
                )

    ctl(
        "positive",
        "unit_graph_is_exactly_H33",
        len(edges27) == 81
        and all(d == 6 for d in deg27)
        and unit_by_hamming[1] == 81
        and unit_by_hamming[2] == 0
        and unit_by_hamming[3] == 0,
        {
            "edges": len(edges27),
            "degree_histogram": count_hist(Counter(deg27)),
            "pairs_by_hamming_distance": count_hist(hamming_pair_counts),
            "unit_pairs_by_hamming_distance": count_hist(unit_by_hamming),
        },
    )
    ctl("positive", "all_351_pairs_classified_by_one_coordinate_rule", sum(hamming_pair_counts.values()) == 351)
    ctl(
        "negative",
        "pair_differing_in_two_coordinates_is_not_unit",
        (X[0] - X[12]).norm2() != ONE_F,
        {"ids": [0, 12], "coords": [idx_coords(0), idx_coords(12)]},
    )
    FAR = num_int(100)
    far_contacts = [i for i, z in enumerate(X) if (z - FAR).norm2() == ONE_F]
    ctl(
        "negative",
        "far_point_100_has_zero_contacts",
        len(far_contacts) == 0 and FAR not in Xset,
        {"contact_count": len(far_contacts)},
    )

    # --- P = sqrt(3) ---
    P_contacts = [i for i, z in enumerate(X) if (z - P).norm2() == ONE_F]
    ctl("positive", "P_is_not_in_X", P not in Xset)
    ctl(
        "positive",
        "P_has_exactly_four_contacts",
        len(P_contacts) == 4,
        {"contact_ids": P_contacts, "contact_coords": [idx_coords(i) for i in P_contacts]},
    )

    deg28 = deg27[:] + [len(P_contacts)]
    for i in P_contacts:
        deg28[i] += 1
    edges28_count = len(edges27) + len(P_contacts)
    require(edges28_count == 85, "28-point unit edge count must be 81+4=85")

    pcontact_dist_sq = ZERO_F
    for i in P_contacts:
        pcontact_dist_sq = f_add(pcontact_dist_sq, (X[i] - P).norm2())
    pcontact_pair_sq = ZERO_F
    for a, b in combinations(P_contacts, 2):
        pcontact_pair_sq = f_add(pcontact_pair_sq, (X[a] - X[b]).norm2())
    ctl(
        "positive",
        "P_to_its_four_contacts_squared_sum_is_4",
        pcontact_dist_sq == f_int(4),
    )

    # --- sumas de distancias cuadradas ---
    sum_from_P = ZERO_F
    sum_norms = ZERO_F
    sum_pts = Z
    for z in X:
        sum_from_P = f_add(sum_from_P, (z - P).norm2())
        sum_norms = f_add(sum_norms, z.norm2())
        sum_pts = sum_pts + z
    centroid = sum_pts / 27
    sum_centered = ZERO_F
    for z in X:
        sum_centered = f_add(sum_centered, (z - centroid).norm2())

    pair_sq = ZERO_F
    for a, b in combinations(range(27), 2):
        pair_sq = f_add(pair_sq, (X[a] - X[b]).norm2())
    pair_sq_ordered = f_scale(pair_sq, Fraction(2, 1))
    pair_sq_28 = f_add(pair_sq, sum_from_P)
    pair_sq_28_ordered = f_scale(pair_sq_28, Fraction(2, 1))

    ctl(
        "positive",
        "pairwise_squared_sum_27_is_729",
        pair_sq == f_int(729),
        {"pairwise_unordered": f_json(pair_sq)},
    )
    ctl(
        "positive",
        "centered_squared_sum_27_is_27",
        sum_centered == f_int(27),
        {"centered_sum": f_json(sum_centered)},
    )

    # --- giro de 120 grados sobre el centroide ---
    zeta2 = ZETA * ZETA
    zeta3 = zeta2 * ZETA
    ctl(
        "positive",
        "zeta_is_primitive_cube_root_of_unity",
        zeta3 == ONE and (zeta2 + ZETA + ONE) == Z and ZETA != ONE,
        {"zeta": point_json(ZETA, True)},
    )

    def rot(z):
        return centroid + ZETA * (z - centroid)

    ctl(
        "positive",
        "120_rotation_about_centroid_preserves_X",
        all(rot(z) in Xset for z in X),
    )
    X_orbits = orbit_partition(X, rot)
    ctl(
        "positive",
        "X_has_nine_3_orbits",
        len(X_orbits) == 9 and all(len(o) == 3 for o in X_orbits),
        {"orbit_sizes": [len(o) for o in X_orbits]},
    )

    # --- enumeracion exhaustiva de centros con >=3 contactos ---
    centers = set()
    triples_total = 0
    noncollinear = 0
    radius_one_triples = 0
    for i, j, k in combinations(range(27), 3):
        triples_total += 1
        q = circumcenter(X[i], X[j], X[k])
        if q is None:
            continue
        noncollinear += 1
        if (X[i] - q).norm2() != ONE_F:
            continue
        # El circuncentro ya equidista; se comprueba tambien para detectar errores.
        if (X[j] - q).norm2() != ONE_F or (X[k] - q).norm2() != ONE_F:
            raise AssertionError("circumcenter exact-equidistance inconsistency")
        radius_one_triples += 1
        centers.add(q)

    sorted_centers = sorted(centers, key=lambda z: (z.re, z.im))
    contacts_map = {}
    for q in sorted_centers:
        cs = [idx for idx, z in enumerate(X) if (z - q).norm2() == ONE_F]
        if len(cs) < 3:
            raise AssertionError("center generated with radius 1 has fewer than 3 contacts")
        contacts_map[q] = cs

    X_centers = [q for q in sorted_centers if q in Xset]
    outside = [q for q in sorted_centers if q not in Xset]
    additional = [q for q in outside if len(contacts_map[q]) >= 4]
    add_index = {q: i for i, q in enumerate(additional)}
    outside_id = {q: i for i, q in enumerate(outside)}

    ctl(
        "positive",
        "all_27_X_points_are_recovered_as_unit_circumcenters",
        len(X_centers) == 27 and Xset.issubset(centers),
        {"X_centers": len(X_centers), "distinct_centers_total": len(sorted_centers)},
    )
    ctl(
        "positive",
        "P_is_an_additional_center_in_the_screen",
        P in add_index and P in outside_id,
        {"P_additional_id": add_index.get(P), "P_screen_id": outside_id.get(P)},
    )
    ctl(
        "negative",
        "X_points_are_not_in_additional_list",
        all(q not in add_index for q in Xset)
        and all(len(contacts_map[q]) == 6 for q in X_centers),
    )
    ctl(
        "negative",
        "far_point_not_in_screen",
        FAR not in centers,
    )
    ctl(
        "negative",
        "centers_with_exactly_3_contacts_are_excluded_from_additional",
        all(len(contacts_map[q]) == 3 for q in outside if q not in add_index),
    )

    outside_hist = Counter(len(contacts_map[q]) for q in outside)

    # --- reconstruccion exacta por 3 vecinos ---
    recon_first = {}
    for q in additional:
        found = None
        for a, b, c in combinations(contacts_map[q], 3):
            r = circumcenter(X[a], X[b], X[c])
            if r is not None:
                if r != q:
                    raise AssertionError("3-contact circumcenter does not reconstruct center")
                found = (a, b, c)
                break
        if found is None:
            raise AssertionError("additional center has no non-collinear contact triple")
        recon_first[q] = found
    ctl(
        "positive",
        "every_additional_center_reconstructed_by_3_contacts",
        len(recon_first) == len(additional),
        {"additional_count": len(additional)},
    )

    # --- orbitas de los puntos adicionales ---
    add_orbits = orbit_partition(additional, rot)
    add_orbit_id = {}
    for oi, orb in enumerate(add_orbits):
        for q in orb:
            add_orbit_id[q] = oi
    P_add_id = add_index[P]
    P_orbit_id = add_orbit_id[P]
    P_orbit_members = [add_index[q] for q in add_orbits[P_orbit_id]]
    ctl(
        "positive",
        "rotation_preserves_additional_set",
        len(add_orbit_id) == len(additional)
        and all(len(o) in (1, 3) for o in add_orbits),
        {
            "orbit_sizes": [len(o) for o in add_orbits],
            "P_orbit_members": P_orbit_members,
        },
    )

    # --- adyacencia unidad entre puntos adicionales ---
    adj_edges = []
    deg_add = [0] * len(additional)
    for i, j in combinations(range(len(additional)), 2):
        if (additional[i] - additional[j]).norm2() == ONE_F:
            adj_edges.append([i, j])
            deg_add[i] += 1
            deg_add[j] += 1

    # --- extra: intersecciones unidad de pares de adicionales con >=3 contactos ---
    # El cribado es exhaustivo: todo punto con >=3 contactos a X es circuncentro
    # exacto de una terna no colineal de sus contactos, y ya esta en 'outside'.
    unit_screen = {}
    for ai, q in enumerate(additional):
        sset = set()
        for sid, s in enumerate(outside):
            if (s - q).norm2() == ONE_F:
                sset.add(sid)
        unit_screen[ai] = sset

    pair_results = []
    positive_pairs = []
    for a, b in combinations(range(len(additional)), 2):
        hits = sorted(unit_screen[a].intersection(unit_screen[b]))
        hit_json = []
        for sid in hits:
            y = outside[sid]
            is_add = y in add_index
            hit_json.append(
                {
                    "screen_id": sid,
                    "is_additional": is_add,
                    "additional_id": add_index[y] if is_add else None,
                    "contact_count": len(contacts_map[y]),
                    "contact_ids": contacts_map[y],
                    "center": point_json(y, True),
                }
            )
        d2 = (additional[a] - additional[b]).norm2()
        d2f = f_float(d2)
        rec = {
            "pair": [a, b],
            "distance_sq_exact": f_expr(d2),
            "distance_approx": math.sqrt(d2f) if d2f > 0.0 else 0.0,
            "has_ge3_outside_hit": bool(hits),
            "hits": hit_json,
        }
        pair_results.append(rec)
        if hits:
            positive_pairs.append([a, b])

    ctl(
        "negative",
        "extra_hits_are_all_outside_X",
        all(y not in Xset for y in outside),
    )
    ctl(
        "positive",
        "screen_contains_P_as_outside_3plus_center",
        P in outside_id,
    )

    # --- serializacion del caso ---
    sum_block = {
        "pairwise_unordered_27": f_json(pair_sq),
        "pairwise_ordered_27": f_json(pair_sq_ordered),
        "sum_from_P_to_X_sq": f_json(sum_from_P),
        "pairwise_unordered_28": f_json(pair_sq_28),
        "pairwise_ordered_28": f_json(pair_sq_28_ordered),
        "centered_about_centroid_27": f_json(sum_centered),
        "sum_norm_sq_X_about_origin": f_json(sum_norms),
        "P_to_its_4_contacts_sq": f_json(pcontact_dist_sq),
        "P_contact_set_pairwise_unordered_sq": f_json(pcontact_pair_sq),
    }

    add_entries = []
    for ai, q in enumerate(additional):
        cs = contacts_map[q]
        tri = recon_first[q]
        add_entries.append(
            {
                "id": ai,
                "screen_id": outside_id[q],
                "is_P": q == P,
                "center": point_json(q, True),
                "contact_count": len(cs),
                "contact_ids": cs,
                "contact_coords": [idx_coords(t) for t in cs],
                "reconstruction_3_neighbors": {
                    "x_ids": list(tri),
                    "x_coords": [idx_coords(t) for t in tri],
                    "circumcenter_equals_center": True,
                },
                "rotation_orbit_id": add_orbit_id[q],
            }
        )

    case_json = {
        "sigma": sign,
        "controls": controls,
        "X": [
            {"id": i, "coords": idx_coords(i), **point_json(z)}
            for i, z in enumerate(X)
        ],
        "injectivity": {"ok": True, "distinct_count": len(X_index)},
        "graph_H33": {
            "ok": True,
            "edges_27": len(edges27),
            "degree_histogram_27": count_hist(Counter(deg27)),
            "pairs_by_hamming_distance": count_hist(hamming_pair_counts),
            "unit_pairs_by_hamming_distance": count_hist(unit_by_hamming),
            "rule": "unit distance iff exactly one of the three indices differs",
        },
        "counts_27_28": {
            "n_points_27": 27,
            "n_points_28": 28,
            "unit_edges_27": len(edges27),
            "unit_edges_28": edges28_count,
            "edges_added_by_P": len(P_contacts),
            "degree_histogram_27": count_hist(Counter(deg27)),
            "degree_histogram_28": count_hist(Counter(deg28)),
        },
        "P": {
            "center": point_json(P, True),
            "in_X": False,
            "contact_count": len(P_contacts),
            "contact_ids": P_contacts,
            "contact_coords": [idx_coords(i) for i in P_contacts],
            "squared_sum_to_contacts": f_json(pcontact_dist_sq),
        },
        "squared_distance_sums": sum_block,
        "rotation_120": {
            "centroid": point_json(centroid, True),
            "zeta": point_json(ZETA, True),
            "X_orbits_ids": [[X_index[z] for z in orb] for orb in X_orbits],
            "X_orbit_sizes": [len(o) for o in X_orbits],
            "additional_orbits_ids": [
                [add_index[z] for z in orb] for orb in add_orbits
            ],
            "additional_orbit_sizes": [len(o) for o in add_orbits],
            "P_orbit_id": P_orbit_id,
            "P_orbit_members": P_orbit_members,
        },
        "exhaustive_center_screen": {
            "method": (
                "All C(27,3) triples; exact circumcenter; retain those with exact "
                "unit circumradius (checked on generating triple); then count all "
                "unit contacts in X. Exhaustive because every circle through >=3 "
                "points of X is the circumcircle of any non-collinear triple of them."
            ),
            "triples_total": triples_total,
            "noncollinear_triples": noncollinear,
            "radius_one_triples": radius_one_triples,
            "unique_centers_with_ge3_contacts": len(sorted_centers),
            "X_centers_count": len(X_centers),
            "outside_X_centers_count": len(outside),
            "outside_X_contact_count_histogram": count_hist(outside_hist),
        },
        "additional_centers_ge4": add_entries,
        "additional_count": len(additional),
        "P_additional_id": P_add_id,
        "adjacency_among_additional": {
            "unit_edges": adj_edges,
            "edge_count": len(adj_edges),
            "degree_by_additional_id": {
                str(i): deg_add[i] for i in range(len(additional))
            },
            "degree_histogram": count_hist(Counter(deg_add)),
        },
        "extra_unit_circle_intersections": {
            "method": (
                "Exact screen of all centers outside X with >=3 unit contacts to X "
                "(circumcenters of triples of X). For each pair of additional centers "
                "A,B, report every screened center Y with |Y-A|=|Y-B|=1. No circle-"
                "intersection formula with new square roots is needed."
            ),
            "screen_centers_outside_X": len(outside),
            "pairs_tested": len(pair_results),
            "pairs_with_hit_count": len(positive_pairs),
            "pairs_with_hit": positive_pairs,
            "pair_results": pair_results,
        },
        "elapsed_seconds": time.perf_counter() - t_case,
    }

    metrics = {
        "pair_sq_27": pair_sq,
        "pair_sq_27_ordered": pair_sq_ordered,
        "sum_from_P_to_X_sq": sum_from_P,
        "pair_sq_28": pair_sq_28,
        "pair_sq_28_ordered": pair_sq_28_ordered,
        "sum_centered_27": sum_centered,
        "sum_norms_X": sum_norms,
        "P_contact_set_pairwise_sq": pcontact_pair_sq,
        "P_to_contacts_sq": pcontact_dist_sq,
        "centroid_re": centroid.re,
        "centroid_im": centroid.im,
    }
    return case_json, metrics, controls


def main():
    t0 = time.perf_counter()
    cases = {}
    metrics_all = {}
    all_controls = []
    for key, sign in (("plus", 1), ("minus", -1)):
        cj, mf, ctr = run_case(sign)
        cases[key] = cj
        metrics_all[key] = mf
        for c in ctr:
            cc = dict(c)
            cc["case"] = key
            all_controls.append(cc)

    mp = metrics_all["plus"]
    mm = metrics_all["minus"]
    cross = {
        "convention": "plus minus (sigma=+1 value minus sigma=-1 value)",
    }
    for key in sorted(mp.keys()):
        if key in mm:
            diff = f_sub(mp[key], mm[key])
            obj = f_json(diff)
            obj["is_zero"] = diff == ZERO_F
            cross[key + "_diff"] = obj

    summary = {
        "ok": True,
        "all_controls_passed": all(c["passed"] for c in all_controls),
        "controls_count": len(all_controls),
        "positive_controls_count": sum(1 for c in all_controls if c["kind"] == "positive"),
        "negative_controls_count": sum(1 for c in all_controls if c["kind"] == "negative"),
        "edges_27_plus": cases["plus"]["counts_27_28"]["unit_edges_27"],
        "edges_27_minus": cases["minus"]["counts_27_28"]["unit_edges_27"],
        "edges_28_plus": cases["plus"]["counts_27_28"]["unit_edges_28"],
        "edges_28_minus": cases["minus"]["counts_27_28"]["unit_edges_28"],
        "P_contacts_plus": cases["plus"]["P"]["contact_count"],
        "P_contacts_minus": cases["minus"]["P"]["contact_count"],
        "additional_count_plus": cases["plus"]["additional_count"],
        "additional_count_minus": cases["minus"]["additional_count"],
        "adjacency_edges_plus": cases["plus"]["adjacency_among_additional"]["edge_count"],
        "adjacency_edges_minus": cases["minus"]["adjacency_among_additional"]["edge_count"],
        "extra_pairs_with_hit_plus": cases["plus"]["extra_unit_circle_intersections"]["pairs_with_hit_count"],
        "extra_pairs_with_hit_minus": cases["minus"]["extra_unit_circle_intersections"]["pairs_with_hit_count"],
    }

    out = {
        "ok": True,
        "description": "Exact radical-field verification of the 27-point configurations X_sigma, P=sqrt(3), 28-point counts, exhaustive >=4-contact centers, C3 orbits, adjacency, and pair-circle extra screen.",
        "field": "K = Q(sqrt(11), sqrt(3), i)",
        "F_basis": list(BASIS_NAMES),
        "controls": {
            "all_passed": all(c["passed"] for c in all_controls),
            "count": len(all_controls),
            "tests": all_controls,
        },
        "sign_difference_plus_minus": cross,
        "cases": cases,
        "summary": summary,
        "elapsed_seconds": time.perf_counter() - t0,
    }
    print(json.dumps(out, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        err = {
            "ok": False,
            "error": repr(exc),
            "traceback": traceback.format_exc(),
        }
        print(json.dumps(err, ensure_ascii=False, indent=2))
        sys.exit(1)
