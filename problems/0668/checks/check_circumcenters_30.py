#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
checks/check_circumcenters_30.py

Independent, exact-arithmetic verification for problems/0668/triple.md.

For each of the two realizations
    X_sigma = D + v D + t {0, 1, exp(sigma*i*pi/3)},  sigma in {+1, -1},
we work in normalized coordinates (x' = x/sqrt(3), y).  Both x' and y lie
in Q(sqrt(33)), and the squared Euclidean distance is

    3 * (x'_1 - x'_2)^2 + (y_1 - y_2)^2.

Hence a contact (distance one) is an exact equality in Q(sqrt(33)).

The script:
  * builds the 27 points of X_sigma;
  * enumerates every circumcenter of every non-collinear triple of X_sigma;
  * keeps all exterior points (not in X_sigma) having at least 3 contacts to X;
  * classifies unit-distance ("internal") edges among those exterior points;
  * checks order 28, order 29 (including adjacent degree 4/3 pairs), and
    order 30 (including [4,4,3] with 2 internal edges, [4,3,3] with 3 edges,
    and any triple with total contacts >= 94);
  * emits exact coordinates and X-contact/triple indices for all candidates
    and for every reported record/example;
  * includes positive and negative controls.

No third-party modules, no file I/O, no network.  A single JSON object is
written to stdout.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json
import sys
import time

FIELD_D = 33
EXAMPLE_CAP = 100
F = Fraction
K0 = (F(0), F(0))
K1 = (F(1), F(0))


# ---------------------------------------------------------------------------
# Exact arithmetic in K = Q(sqrt(33)).
# An element is a pair (a, b) of Fractions representing a + b*sqrt(33).
# ---------------------------------------------------------------------------

def rat(n, d=1):
    return (F(n, d), F(0))


def sqrtpart(n, d=1):
    return (F(0), F(n, d))


def kadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def ksub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def kneg(x):
    return (-x[0], -x[1])


def kscale(x, c):
    if not isinstance(c, Fraction):
        c = F(c)
    return (x[0] * c, x[1] * c)


def kmul(x, y):
    a, b = x
    c, d = y
    return (a * c + FIELD_D * b * d, a * d + b * c)


def kdiv(x, y):
    a, b = x
    c, d = y
    den = c * c - FIELD_D * d * d
    if den == 0:
        raise ZeroDivisionError("division by zero in Q(sqrt(33))")
    return ((a * c - FIELD_D * b * d) / den,
            (b * c - a * d) / den)


def kjson(z):
    """JSON array [a_num, a_den, b_num, b_den] for a + b*sqrt(33)."""
    a, b = z
    return [a.numerator, a.denominator, b.numerator, b.denominator]


def kstr(z):
    a, b = z
    if b == 0:
        return str(a)
    if a == 0:
        if b == 1:
            return "sqrt(33)"
        if b == -1:
            return "-sqrt(33)"
        return f"{b}*sqrt(33)"
    sign = "+" if b > 0 else "-"
    bb = abs(b)
    term = "sqrt(33)" if bb == 1 else f"{bb}*sqrt(33)"
    return f"{a} {sign} {term}"


def point_payload(p):
    return {
        "x": kjson(p[0]),
        "y": kjson(p[1]),
        "x_str": kstr(p[0]),
        "y_str": kstr(p[1]),
    }


# ---------------------------------------------------------------------------
# Points in normalized coordinates (x', y) and the metric 3*x'^2 + y^2.
# ---------------------------------------------------------------------------

def padd(p, q):
    return (kadd(p[0], q[0]), kadd(p[1], q[1]))


def psub(p, q):
    return (ksub(p[0], q[0]), ksub(p[1], q[1]))


def dist2(p, q):
    dx = ksub(p[0], q[0])
    dy = ksub(p[1], q[1])
    return kadd(kscale(kmul(dx, dx), 3), kmul(dy, dy))


def is_unit(p, q):
    return dist2(p, q) == K1


def contacts_of(q, X):
    return [i for i, p in enumerate(X) if is_unit(q, p)]


def build_X(sigma):
    """
    Build X_sigma = D + vD + t*T_sigma in normalized coordinates.

    D_norm:
      0, (1/2, 1/2), (1/2, -1/2).

    v = (5 + i*sqrt(11))/6:
      vD_norm:
        0,
        (5/12 - sqrt(33)/36,  5/12 + sqrt(33)/12),
        (5/12 + sqrt(33)/36, -5/12 + sqrt(33)/12).

    t = (sqrt(3) - i*sqrt(33))/6:
      t*1       -> (1/6, -sqrt(33)/6),
      t*e^{+i*pi/3} -> ((1 + sqrt(33))/12,  1/4 - sqrt(33)/12),
      t*e^{-i*pi/3} -> ((1 - sqrt(33))/12, -1/4 - sqrt(33)/12).

    Index convention: index = 9*i + 3*j + k for D[i] + vD[j] + T[k].
    """
    D = [
        (K0, K0),
        (rat(1, 2), rat(1, 2)),
        (rat(1, 2), rat(-1, 2)),
    ]
    vD = [
        (K0, K0),
        (kadd(rat(5, 12), sqrtpart(-1, 36)),
         kadd(rat(5, 12), sqrtpart(1, 12))),
        (kadd(rat(5, 12), sqrtpart(1, 36)),
         kadd(rat(-5, 12), sqrtpart(1, 12))),
    ]
    T = [
        (K0, K0),
        (rat(1, 6), sqrtpart(-1, 6)),
    ]
    if sigma == 1:
        T.append((kadd(rat(1, 12), sqrtpart(1, 12)),
                  kadd(rat(1, 4), sqrtpart(-1, 12))))
    elif sigma == -1:
        T.append((kadd(rat(1, 12), sqrtpart(-1, 12)),
                  kadd(rat(-1, 4), sqrtpart(-1, 12))))
    else:
        raise ValueError("sigma must be +1 or -1")

    X = []
    labels = []
    for i in range(3):
        for j in range(3):
            for k in range(3):
                X.append(padd(padd(D[i], vD[j]), T[k]))
                labels.append([i, j, k])
    return X, labels


def circumcenter(p1, p2, p3):
    """
    Exact circumcenter in normalized coordinates with metric 3x'^2 + y^2.
    Returns None for a collinear triple.

    Equalities dist(p,p1)=dist(p,p2)=dist(p,p3) give two linear equations:
      6*(x2-x1)*x + 2*(y2-y1)*y = 3*(x2^2-x1^2) + (y2^2-y1^2),
      6*(x3-x1)*x + 2*(y3-y1)*y = 3*(x3^2-x1^2) + (y3^2-y1^2).
    """
    x1, y1 = p1
    x2, y2 = p2
    x3, y3 = p3

    dx21 = ksub(x2, x1)
    dy21 = ksub(y2, y1)
    dx31 = ksub(x3, x1)
    dy31 = ksub(y3, y1)

    A1 = kscale(dx21, 6)
    B1 = kscale(dy21, 2)
    A2 = kscale(dx31, 6)
    B2 = kscale(dy31, 2)

    C1 = kadd(kscale(ksub(kmul(x2, x2), kmul(x1, x1)), 3),
              ksub(kmul(y2, y2), kmul(y1, y1)))
    C2 = kadd(kscale(ksub(kmul(x3, x3), kmul(x1, x1)), 3),
              ksub(kmul(y3, y3), kmul(y1, y1)))

    det = ksub(kmul(A1, B2), kmul(A2, B1))
    if det == K0:
        return None

    x = kdiv(ksub(kmul(C1, B2), kmul(C2, B1)), det)
    y = kdiv(ksub(kmul(A1, C2), kmul(A2, C1)), det)
    return (x, y)


def centroid(X):
    n = len(X)
    sx = K0
    sy = K0
    for p in X:
        sx = kadd(sx, p[0])
        sy = kadd(sy, p[1])
    c = F(1, n)
    return (kscale(sx, c), kscale(sy, c))


def rotate120(q, center, direction=1):
    """
    Rotate q by direction*120 degrees around center.
    In normalized coordinates (x'=x/sqrt(3), y), a +120 degree rotation
    sends relative (dx', dy) to (-dx'/2 - dy/2, 3*dx'/2 - dy/2).
    """
    dx = ksub(q[0], center[0])
    dy = ksub(q[1], center[1])
    if direction == 1:
        nx = kadd(center[0],
                  kadd(kscale(dx, F(-1, 2)), kscale(dy, F(-1, 2))))
        ny = kadd(center[1],
                  kadd(kscale(dx, F(3, 2)), kscale(dy, F(-1, 2))))
    else:
        nx = kadd(center[0],
                  kadd(kscale(dx, F(-1, 2)), kscale(dy, F(1, 2))))
        ny = kadd(center[1],
                  kadd(kscale(dx, F(-3, 2)), kscale(dy, F(-1, 2))))
    return (nx, ny)


def equilateral_third(p, q, sign):
    """
    Given a unit-distance pair p,q, return one of the two third vertices
    of an equilateral triangle on pq, in normalized coordinates.
    """
    mx = kscale(kadd(p[0], q[0]), F(1, 2))
    my = kscale(kadd(p[1], q[1]), F(1, 2))
    dx = ksub(q[0], p[0])
    dy = ksub(q[1], p[1])
    if sign == 1:
        return (ksub(mx, kscale(dy, F(1, 2))),
                kadd(my, kscale(dx, F(3, 2))))
    return (kadd(mx, kscale(dy, F(1, 2))),
            ksub(my, kscale(dx, F(3, 2))))


def union_contact_count(X, extra_points):
    pts = list(X) + list(extra_points)
    total = 0
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            if is_unit(pts[i], pts[j]):
                total += 1
    return total


def edge_type_key(d1, d2):
    a, b = sorted((d1, d2), reverse=True)
    return f"{a}-{b}"


def comb2(n):
    if n < 2:
        return 0
    return n * (n - 1) // 2


# ---------------------------------------------------------------------------
# Counting triples by number of internal edges, grouped by X-degrees.
# ---------------------------------------------------------------------------

def scan_same_group(G, adj):
    """Counts triples from one degree group by number of induced edges 0..3."""
    G = sorted(G)
    n = len(G)
    counts = {0: 0, 1: 0, 2: 0, 3: 0}
    if n < 3:
        return counts

    Gset = set(G)
    degG = {v: len(adj[v] & Gset) for v in G}
    EG = sum(degG.values()) // 2

    c3 = 0
    for u in G:
        Nu = adj[u] & Gset
        for v in Nu:
            if v <= u:
                continue
            common = Nu & adj[v]
            for w in common:
                if w > v:
                    c3 += 1

    wedge_sum = sum(comb2(degG[v]) for v in G)
    c2 = wedge_sum - 3 * c3
    edge_incidences = EG * (n - 2)
    c1 = edge_incidences - 3 * c3 - 2 * c2
    total = n * (n - 1) * (n - 2) // 6
    c0 = total - c1 - c2 - c3

    counts[0] = c0
    counts[1] = c1
    counts[2] = c2
    counts[3] = c3
    return counts


def scan_two_one(A, B, adj):
    """
    Counts triples with two vertices from A and one from B, by number of
    induced internal edges 0..3.  A and B are disjoint degree groups.
    """
    A = sorted(A)
    B = sorted(B)
    nA = len(A)
    nB = len(B)
    counts = {0: 0, 1: 0, 2: 0, 3: 0}
    if nA < 2 or nB < 1:
        return counts

    Aset = set(A)
    degA = {a: len(adj[a] & Aset) for a in A}
    EA = sum(degA.values()) // 2

    for b in B:
        Sset = adj[b] & Aset
        s = len(Sset)
        t = nA - s

        if s >= 2:
            sum_inside = sum(len(adj[a] & Sset) for a in Sset)
            ESS = sum_inside // 2
        else:
            ESS = 0

        sumdegS = sum(degA[a] for a in Sset)
        EST = sumdegS - 2 * ESS
        ETT = EA - ESS - EST

        counts[3] += ESS
        counts[2] += (comb2(s) - ESS) + EST
        counts[1] += (s * t - EST) + ETT
        counts[0] += comb2(t) - ETT

    return counts


def scan_three_distinct(A, B, C, adj):
    """Fallback for three distinct degree groups (not expected for {3,4})."""
    counts = {0: 0, 1: 0, 2: 0, 3: 0}
    for a in A:
        for b in B:
            eab = 1 if b in adj[a] else 0
            for c in C:
                e = eab + (1 if c in adj[a] else 0) + (1 if c in adj[b] else 0)
                counts[e] += 1
    return counts


def iter_examples_same(G, target_e, adj):
    G = sorted(G)
    n = len(G)
    if n < 3:
        return
    Gset = set(G)

    if target_e == 3:
        for u in G:
            Nu = adj[u] & Gset
            for v in sorted(Nu):
                if v <= u:
                    continue
                common = Nu & adj[v]
                for w in sorted(common):
                    if w > v:
                        yield (u, v, w)

    elif target_e == 2:
        for w in G:
            Nw = sorted(adj[w] & Gset)
            for ii in range(len(Nw)):
                u = Nw[ii]
                for jj in range(ii + 1, len(Nw)):
                    v = Nw[jj]
                    if v not in adj[u]:
                        yield tuple(sorted((u, v, w)))

    elif target_e == 1:
        for u in G:
            for v in sorted(adj[u] & Gset):
                if v <= u:
                    continue
                for w in G:
                    if w == u or w == v:
                        continue
                    if w not in adj[u] and w not in adj[v]:
                        yield tuple(sorted((u, v, w)))

    elif target_e == 0:
        for ii in range(n):
            u = G[ii]
            for jj in range(ii + 1, n):
                v = G[jj]
                if v in adj[u]:
                    continue
                for kk in range(jj + 1, n):
                    w = G[kk]
                    if w not in adj[u] and w not in adj[v]:
                        yield (u, v, w)


def find_examples_same(G, target_e, adj, cap):
    out = []
    if cap <= 0:
        return out
    for t in iter_examples_same(G, target_e, adj):
        out.append(t)
        if len(out) >= cap:
            break
    return out


def iter_examples_two_one(A, B, target_e, adj):
    A = sorted(A)
    B = sorted(B)
    if len(A) < 2 or not B:
        return
    Aset = set(A)

    for b in B:
        Sset = adj[b] & Aset
        Tset = Aset - Sset
        S = sorted(Sset)
        T = sorted(Tset)

        if target_e == 3:
            for a1 in S:
                for a2 in sorted(adj[a1] & Sset):
                    if a2 > a1:
                        yield tuple(sorted((a1, a2, b)))

        elif target_e == 2:
            # Non-edge inside S: both A-vertices adjacent to b, not to each other.
            for a1 in S:
                for a2 in sorted((Sset - adj[a1]) - {a1}):
                    if a2 > a1:
                        yield tuple(sorted((a1, a2, b)))
            # Edge between S and T: one A-vertex adjacent to b and to the other.
            for a1 in S:
                for a2 in sorted(adj[a1] & Tset):
                    yield tuple(sorted((a1, a2, b)))

        elif target_e == 1:
            # Non-edge between S and T: exactly one adjacency to b.
            for a1 in S:
                for a2 in sorted(Tset - adj[a1]):
                    yield tuple(sorted((a1, a2, b)))
            # Edge inside T: neither vertex adjacent to b.
            for a1 in T:
                for a2 in sorted(adj[a1] & Tset):
                    if a2 > a1:
                        yield tuple(sorted((a1, a2, b)))

        elif target_e == 0:
            # Non-edge inside T: no vertex adjacent to b.
            for a1 in T:
                for a2 in sorted((Tset - adj[a1]) - {a1}):
                    if a2 > a1:
                        yield tuple(sorted((a1, a2, b)))


def find_examples_two_one(A, B, target_e, adj, cap):
    out = []
    if cap <= 0:
        return out
    for t in iter_examples_two_one(A, B, target_e, adj):
        out.append(t)
        if len(out) >= cap:
            break
    return out


# ---------------------------------------------------------------------------
# Main analysis for one X_sigma.
# ---------------------------------------------------------------------------

def analyze_sigma(sigma):
    X, labels = build_X(sigma)
    nX = len(X)
    Xset = set(X)
    total_X_triples = nX * (nX - 1) * (nX - 2) // 6

    # Contacts internal to X.
    x_edges = []
    x_deg = [0] * nX
    for i in range(nX):
        for j in range(i + 1, nX):
            if is_unit(X[i], X[j]):
                x_edges.append((i, j))
                x_deg[i] += 1
                x_deg[j] += 1

    # Every circumcenter of a non-collinear triple of X.
    centers = {}
    collinear = []
    noncollinear_count = 0
    for i in range(nX):
        for j in range(i + 1, nX):
            for k in range(j + 1, nX):
                c = circumcenter(X[i], X[j], X[k])
                if c is None:
                    collinear.append((i, j, k))
                    continue
                noncollinear_count += 1
                rec = centers.get(c)
                if rec is None:
                    centers[c] = {
                        "first_triple": (i, j, k),
                        "triple_count": 1,
                    }
                else:
                    rec["triple_count"] += 1

    # Classify unique circumcenters.
    candidates_raw = []
    in_X_unit_centers = []
    in_X_other_centers = []
    rejected_lt3_count = 0
    rejected_point = None
    rejected_example = None

    for c, rec in centers.items():
        cont = contacts_of(c, X)
        d = len(cont)
        if c in Xset:
            item = {
                "point": c,
                "contacts": cont,
                "first_triple": rec["first_triple"],
                "triple_count": rec["triple_count"],
            }
            if d >= 3:
                in_X_unit_centers.append(item)
            else:
                in_X_other_centers.append(item)
            continue

        if d >= 3:
            candidates_raw.append({
                "point": c,
                "contacts": cont,
                "degree": d,
                "first_triple": rec["first_triple"],
                "circumcenter_triple_count": rec["triple_count"],
            })
        else:
            rejected_lt3_count += 1
            if rejected_example is None:
                tri = rec["first_triple"]
                r2a = dist2(c, X[tri[0]])
                r2b = dist2(c, X[tri[1]])
                r2c = dist2(c, X[tri[2]])
                rejected_point = c
                rejected_example = {
                    "witness_triple": list(tri),
                    "center": point_payload(c),
                    "circumradius_squared": kjson(r2a),
                    "circumradius_squared_str": kstr(r2a),
                    "radius_nonunit": bool(r2a != K1),
                    "radius_equal_on_all_three_witness_vertices":
                        bool(r2a == r2b == r2c),
                    "contact_count_to_X": d,
                    "contact_indices_X": cont,
                }

    # Deterministic ordering of exterior candidates.
    def cand_sort_key(rec):
        p = rec["point"]
        return (-rec["degree"], p[0][0], p[0][1], p[1][0], p[1][1])

    candidates_raw.sort(key=cand_sort_key)
    point_to_id = {rec["point"]: idx for idx, rec in enumerate(candidates_raw)}

    all_contact_triples_recompute_center = True
    for cid, rec in enumerate(candidates_raw):
        rec["id"] = cid
        cont = rec["contacts"]
        cts = []
        for a, b, cidx in combinations(cont, 3):
            cts.append([a, b, cidx])
            cc = circumcenter(X[a], X[b], X[cidx])
            if cc != rec["point"]:
                all_contact_triples_recompute_center = False
        rec["contact_triples"] = cts
        # Canonical witness is the first triple of unit contacts.
        rec["witness_triple"] = list(cts[0])
        rec["witness_is_contact_triple"] = True

    # Complete negative-control flags for rejected examples.
    if rejected_example is not None:
        rejected_example["excluded_from_candidates"] = bool(
            (rejected_point not in point_to_id) and (rejected_point not in Xset)
        )
        rejected_example["in_X"] = bool(rejected_point in Xset)

    in_X_unit_info = {
        "count_distinct_in_X_unit_centers": len(in_X_unit_centers),
        "excluded_from_candidates_because_in_X": True,
        "contact_degrees_to_X_would_be": sorted(
            set(len(r["contacts"]) for r in in_X_unit_centers)
        ),
    }
    if in_X_unit_centers:
        ex = in_X_unit_centers[0]
        in_X_unit_info["example_point"] = point_payload(ex["point"])
        in_X_unit_info["example_contact_triple"] = list(
            next(combinations(ex["contacts"], 3))
        )
        in_X_unit_info["example_contacts_X"] = ex["contacts"]
        in_X_unit_info["example_degree_to_X"] = len(ex["contacts"])

    degrees = [rec["degree"] for rec in candidates_raw]
    m = len(candidates_raw)

    # Internal unit-distance graph on exterior candidates, plus order-29 scan.
    adj = [set() for _ in range(m)]
    internal_edges = []
    edge_type_counts = {}
    max29 = None
    max29_pair_ids = []

    for i in range(m):
        pi = candidates_raw[i]["point"]
        di = degrees[i]
        for j in range(i + 1, m):
            pj = candidates_raw[j]["point"]
            dj = degrees[j]
            e = is_unit(pi, pj)
            if e:
                adj[i].add(j)
                adj[j].add(i)
                internal_edges.append((i, j))
                key = edge_type_key(di, dj)
                edge_type_counts[key] = edge_type_counts.get(key, 0) + 1

            total29 = 81 + di + dj + (1 if e else 0)
            if max29 is None or total29 > max29:
                max29 = total29
                max29_pair_ids = [(i, j)]
            elif total29 == max29:
                max29_pair_ids.append((i, j))

    edge_type_counts = {k: edge_type_counts[k] for k in sorted(edge_type_counts)}

    # Known positive-control points: P = sqrt(3) -> (1,0) normalized,
    # and its two 120-degree rotations around the centroid M.
    P = (K1, K0)
    M = centroid(X)
    known_pts = [
        ("P", P),
        ("rotate_plus120_P", rotate120(P, M, 1)),
        ("rotate_minus120_P", rotate120(P, M, -1)),
    ]
    expected_P_contacts = [4, 7, 9, 18]
    known_info = []
    for name, q in known_pts:
        cont = contacts_of(q, X)
        cid = point_to_id.get(q)
        payload = {
            "name": name,
            "point": point_payload(q),
            "direct_contacts_X": cont,
            "degree_X": len(cont),
            "found_as_candidate": cid is not None,
            "candidate_id": cid,
        }
        if name == "P":
            payload["contacts_equal_expected_4_7_9_18"] = bool(
                cont == expected_P_contacts
            )
        known_info.append(payload)

    known_ids = [info["candidate_id"] for info in known_info
                 if info["candidate_id"] is not None]
    known_all_found = (
        all(info["found_as_candidate"] and info["degree_X"] == 4
            for info in known_info)
        and len(known_ids) == 3
        and len(set(known_ids)) == 3
    )

    # Theorem control: pairwise squared distance = (7 - sigma*sqrt(33))/6.
    expected_pair_d2 = (F(7, 6), F(-sigma, 6))
    known_pair_distances = []
    known_pair_matches = True
    known_pair_none_unit = True
    for a in range(3):
        for b in range(a + 1, 3):
            d2 = dist2(known_pts[a][1], known_pts[b][1])
            eq = (d2 == expected_pair_d2)
            is_u = (d2 == K1)
            if not eq:
                known_pair_matches = False
            if is_u:
                known_pair_none_unit = False
            known_pair_distances.append({
                "pair": [known_pts[a][0], known_pts[b][0]],
                "dist2": kjson(d2),
                "dist2_str": kstr(d2),
                "equals_(7-sigma*sqrt33)/6": bool(eq),
                "is_unit": bool(is_u),
            })

    # X payload for exact external reproduction of contact indices.
    X_payload = []
    for idx in range(nX):
        item = {"index": idx, "components_ijk": labels[idx]}
        item.update(point_payload(X[idx]))
        X_payload.append(item)

    # Negative control: collinearity is skipped.
    synthetic_collinear_skipped = (
        circumcenter((K0, K0), (K1, K0), (kscale(K1, 2), K0)) is None
    )

    # Negative control: exterior unit-circle intersections with exactly 2
    # contacts are found by equilateral completions but are not candidates.
    seen_eq = set()
    eq_hist = {}
    deg2_control = None
    for u, v in x_edges:
        for sgn in (1, -1):
            q = equilateral_third(X[u], X[v], sgn)
            if q in seen_eq:
                continue
            seen_eq.add(q)
            cont = contacts_of(q, X)
            d = len(cont)
            eq_hist[d] = eq_hist.get(d, 0) + 1
            if deg2_control is None and q not in Xset and d == 2:
                deg2_control = {
                    "point": point_payload(q),
                    "degree_X": 2,
                    "contacts_X": cont,
                    "equilateral_edge_witness": [u, v],
                    "is_exterior": bool(q not in Xset),
                    "excluded_from_candidates": bool(q not in point_to_id),
                }
    eq_hist_json = {str(k): eq_hist[k] for k in sorted(eq_hist)}

    # Candidate output.
    candidates_json = []
    for rec in candidates_raw:
        p = rec["point"]
        cid = rec["id"]
        item = {
            "id": cid,
            "degree_X": rec["degree"],
            "contacts_X": rec["contacts"],
            "witness_triple": list(rec["witness_triple"]),
            "contact_triples": rec["contact_triples"],
            "first_encountered_triple": list(rec["first_triple"]),
            "circumcenter_triple_count_all_radii":
                rec["circumcenter_triple_count"],
            "internal_degree": len(adj[cid]),
            "internal_neighbors": sorted(adj[cid]),
        }
        item.update(point_payload(p))
        candidates_json.append(item)

    internal_edges_json = []
    for i, j in internal_edges:
        internal_edges_json.append({
            "u": i,
            "v": j,
            "degrees_X": [degrees[i], degrees[j]],
            "type": edge_type_key(degrees[i], degrees[j]),
        })

    degree_hist = {}
    for d in degrees:
        degree_hist[d] = degree_hist.get(d, 0) + 1
    degree_hist_json = {str(k): degree_hist[k] for k in sorted(degree_hist)}

    # ---------------------------------------------------------------------
    # Record builders.  Each record embeds exact coordinates and a direct
    # recount of all contacts in X union the added points.
    # ---------------------------------------------------------------------

    pair_cache = {}
    triple_cache = {}

    def point_brief(cid):
        rec = candidates_raw[cid]
        p = rec["point"]
        item = {
            "id": cid,
            "degree_X": rec["degree"],
            "contacts_X": rec["contacts"],
        }
        item.update(point_payload(p))
        return item

    def make_pair_record(i, j):
        key = (i, j) if i < j else (j, i)
        if key in pair_cache:
            return pair_cache[key]
        i, j = key
        is_edge = j in adj[i]
        di = degrees[i]
        dj = degrees[j]
        total = 81 + di + dj + (1 if is_edge else 0)
        direct = union_contact_count(
            X, [candidates_raw[i]["point"], candidates_raw[j]["point"]]
        )
        rec = {
            "ids": [i, j],
            "degrees_X": [di, dj],
            "adjacent_internal": bool(is_edge),
            "points": [point_brief(i), point_brief(j)],
            "total_contacts": total,
            "direct_union_contact_count": direct,
            "verified": bool(direct == total),
        }
        pair_cache[key] = rec
        return rec

    def make_triple_record(ids):
        key = tuple(sorted(ids))
        if key in triple_cache:
            return triple_cache[key]
        a, b, c = key
        e_list = []
        if b in adj[a]:
            e_list.append([a, b])
        if c in adj[a]:
            e_list.append([a, c])
        if c in adj[b]:
            e_list.append([b, c])
        ds = [degrees[a], degrees[b], degrees[c]]
        total = 81 + sum(ds) + len(e_list)
        direct = union_contact_count(
            X, [candidates_raw[a]["point"],
                candidates_raw[b]["point"],
                candidates_raw[c]["point"]]
        )
        rec = {
            "ids": [a, b, c],
            "degrees_X": ds,
            "degree_pattern_descending": sorted(ds, reverse=True),
            "internal_edges": e_list,
            "internal_edge_count": len(e_list),
            "points": [point_brief(a), point_brief(b), point_brief(c)],
            "total_contacts": total,
            "direct_union_contact_count": direct,
            "verified": bool(direct == total),
        }
        triple_cache[key] = rec
        return rec

    # Order 28.
    degree4_ids = [i for i in range(m) if degrees[i] == 4]
    max28 = (81 + max(degrees)) if degrees else None
    block_28 = {
        "formula": "81 + degree_X(single added exterior point)",
        "max_contacts_28": max28,
        "degree4_count": len(degree4_ids),
        "degree4_candidate_ids": degree4_ids,
        "degree4_points": [point_brief(i) for i in degree4_ids[:EXAMPLE_CAP]],
    }

    # Order 29.
    adj_43_ids = [
        (i, j) for i, j in internal_edges
        if edge_type_key(degrees[i], degrees[j]) == "4-3"
    ]
    adj_44_ids = [
        (i, j) for i, j in internal_edges
        if edge_type_key(degrees[i], degrees[j]) == "4-4"
    ]

    def pair_block(ids_list):
        ex_ids = ids_list[:EXAMPLE_CAP]
        return {
            "exists": bool(len(ids_list) > 0),
            "count": len(ids_list),
            "examples_limit": EXAMPLE_CAP,
            "examples_truncated": bool(len(ids_list) > EXAMPLE_CAP),
            "examples": [make_pair_record(i, j) for i, j in ex_ids],
        }

    block_29 = {
        "formula": "81 + degree_X(u) + degree_X(v) + 1_{u~v internal}",
        "max_contacts_29": max29,
        "max_pairs": pair_block(max29_pair_ids),
        "adjacent_pairs_deg4_deg3": pair_block(adj_43_ids),
        "adjacent_pairs_deg4_deg4": pair_block(adj_44_ids),
        "note": ("A 4-3 adjacent pair gives 89 contacts; an adjacent 4-4 pair "
                 "would give 90 contacts."),
    }

    # Order 30: scan all degree patterns by induced internal edge count.
    groups = {}
    for cid, d in enumerate(degrees):
        groups.setdefault(d, []).append(cid)
    dvals = sorted(groups)
    pattern_counts_desc = {}
    pattern_stats = []
    record_patterns = []
    max30 = None

    for pat_asc_tuple in combinations_with_replacement(dvals, 3):
        pat_asc = list(pat_asc_tuple)
        pat_desc = sorted(pat_asc, reverse=True)
        pat_desc_key = tuple(pat_desc)

        if pat_asc[0] == pat_asc[1] == pat_asc[2]:
            counts = scan_same_group(groups[pat_asc[0]], adj)
            n = len(groups[pat_asc[0]])
            expected = n * (n - 1) * (n - 2) // 6
        elif pat_asc[0] == pat_asc[1]:
            counts = scan_two_one(groups[pat_asc[0]], groups[pat_asc[2]], adj)
            n = len(groups[pat_asc[0]])
            s = len(groups[pat_asc[2]])
            expected = comb2(n) * s
        elif pat_asc[1] == pat_asc[2]:
            counts = scan_two_one(groups[pat_asc[1]], groups[pat_asc[0]], adj)
            n = len(groups[pat_asc[1]])
            s = len(groups[pat_asc[0]])
            expected = comb2(n) * s
        else:
            counts = scan_three_distinct(
                groups[pat_asc[0]], groups[pat_asc[1]], groups[pat_asc[2]], adj
            )
            expected = (len(groups[pat_asc[0]]) *
                        len(groups[pat_asc[1]]) *
                        len(groups[pat_asc[2]]))

        pattern_counts_desc[pat_desc_key] = counts

        max_e = None
        for e in (3, 2, 1, 0):
            if counts[e] > 0:
                max_e = e
                break
        max_total = (81 + sum(pat_desc) + max_e) if max_e is not None else None

        pattern_stats.append({
            "degree_pattern_descending": pat_desc,
            "counts_by_internal_edges": {str(e): counts[e] for e in (0, 1, 2, 3)},
            "expected_total_triples": expected,
            "counts_sum_equals_expected": bool(sum(counts.values()) == expected),
            "max_internal_edges": max_e,
            "max_total_contacts": max_total,
        })

        if max_total is not None:
            if max30 is None or max_total > max30:
                max30 = max_total

        for e in (0, 1, 2, 3):
            if counts[e] > 0:
                total = 81 + sum(pat_desc) + e
                if total >= 94:
                    record_patterns.append((pat_desc, e, total, counts[e]))

    def examples_for_pattern(pat_desc, e, cap=EXAMPLE_CAP):
        pat_desc = list(pat_desc)
        counts = pattern_counts_desc.get(tuple(pat_desc))
        if counts is None:
            return 0, []
        count = counts.get(e, 0)
        if count <= 0 or cap <= 0:
            return count, []

        if pat_desc[0] == pat_desc[1] == pat_desc[2]:
            ids = find_examples_same(
                groups.get(pat_desc[0], []), e, adj, cap
            )
        elif pat_desc[0] == pat_desc[1]:
            ids = find_examples_two_one(
                groups.get(pat_desc[0], []), groups.get(pat_desc[2], []),
                e, adj, cap
            )
        elif pat_desc[1] == pat_desc[2]:
            ids = find_examples_two_one(
                groups.get(pat_desc[1], []), groups.get(pat_desc[0], []),
                e, adj, cap
            )
        else:
            ids = []
            A = groups.get(pat_desc[0], [])
            B = groups.get(pat_desc[1], [])
            C = groups.get(pat_desc[2], [])
            for a in A:
                for b in B:
                    eab = 1 if b in adj[a] else 0
                    for c in C:
                        ee = eab
                        if c in adj[a]:
                            ee += 1
                        if c in adj[b]:
                            ee += 1
                        if ee == e:
                            ids.append(tuple(sorted((a, b, c))))
                            if len(ids) >= cap:
                                break
                    if len(ids) >= cap:
                        break
                if len(ids) >= cap:
                    break
        return count, ids

    def triple_examples_block(count, ids):
        return {
            "exists": bool(count > 0),
            "count": count,
            "examples_limit": EXAMPLE_CAP,
            "examples_truncated": bool(count > EXAMPLE_CAP),
            "examples_complete_when_count_le_limit":
                bool(count > EXAMPLE_CAP or len(ids) == count),
            "examples_found_when_count_positive":
                bool(count == 0 or len(ids) > 0),
            "examples": [make_triple_record(t) for t in ids],
        }

    # Specifically requested order-30 patterns.
    count_443_2, ids_443_2 = examples_for_pattern([4, 4, 3], 2)
    target_443 = triple_examples_block(count_443_2, ids_443_2)

    count_433_3, ids_433_3 = examples_for_pattern([4, 3, 3], 3)
    target_433 = triple_examples_block(count_433_3, ids_433_3)

    # All triples with total contacts >= 94 (covers the two target patterns,
    # and also any unexpected pattern such as 4-4-4 with an edge, etc.).
    record_patterns_sorted = sorted(record_patterns, key=lambda x: (x[0], x[1]))
    record_examples = []
    record_total_count = 0
    record_truncated = False
    for pat_desc, e, total, cnt in record_patterns_sorted:
        record_total_count += cnt
        c_found, ids = examples_for_pattern(pat_desc, e, EXAMPLE_CAP)
        if c_found != cnt or len(ids) < cnt:
            record_truncated = True
        for t in ids:
            record_examples.append(make_triple_record(t))

    block_ge94 = {
        "exists": bool(record_total_count > 0),
        "count": record_total_count,
        "examples_limit_per_degree_pattern_and_edge_count": EXAMPLE_CAP,
        "examples_truncated": bool(record_truncated),
        "examples": record_examples,
    }

    # If no >=94 record exists, still emit examples attaining the actual max.
    max30_block = None
    if max30 is not None and max30 < 94:
        max30_total_count = 0
        max30_ids = []
        max30_truncated = False
        for pat_desc_key, counts in pattern_counts_desc.items():
            base = 81 + sum(pat_desc_key)
            for e in (0, 1, 2, 3):
                if counts[e] > 0 and base + e == max30:
                    max30_total_count += counts[e]
                    c_found, ids = examples_for_pattern(
                        pat_desc_key, e, EXAMPLE_CAP
                    )
                    if c_found != counts[e] or len(ids) < counts[e]:
                        max30_truncated = True
                    max30_ids.extend(ids)
        max30_block = {
            "count": max30_total_count,
            "examples_limit": EXAMPLE_CAP,
            "examples_truncated": bool(max30_truncated),
            "examples": [make_triple_record(t) for t in max30_ids],
        }

    block_30 = {
        "formula": "81 + degree_X(u)+degree_X(v)+degree_X(w) + internal_edges_in_triple",
        "note_allowed_degree_values": dvals,
        "max_contacts_30": max30,
        "triples_total_at_least_94": block_ge94,
        "target_4_4_3_with_2_internal_edges": target_443,
        "target_4_3_3_with_3_internal_edges": target_433,
        "max_triples_below_94_when_applicable": max30_block,
        "pattern_scan": pattern_stats,
    }

    # Direct verification summary over every emitted pair/triple example.
    all_pair_examples_direct_verified = all(
        rec["verified"] for rec in pair_cache.values()
    )
    all_triple_examples_direct_verified = all(
        rec["verified"] for rec in triple_cache.values()
    )

    # Positive and negative controls.
    in_X_unit_exclusion_ok = bool(
        len(in_X_unit_centers) > 0
        and all(rec["point"] not in Xset for rec in candidates_raw)
    )
    nonunit_rejected_ok = bool(
        rejected_example is not None
        and rejected_example.get("excluded_from_candidates")
        and rejected_example.get("radius_nonunit")
        and rejected_example.get("radius_equal_on_all_three_witness_vertices")
    )
    deg2_exclusion_ok = bool(
        deg2_control is not None
        and deg2_control.get("is_exterior")
        and deg2_control.get("excluded_from_candidates")
    )
    all_candidate_witnesses_are_contacts = all(
        rec["witness_is_contact_triple"]
        and rec["witness_triple"] in rec["contact_triples"]
        for rec in candidates_raw
    )
    all_witness_circumcenters_match = all(
        circumcenter(
            X[rec["witness_triple"][0]],
            X[rec["witness_triple"][1]],
            X[rec["witness_triple"][2]],
        ) == rec["point"]
        for rec in candidates_raw
    )

    controls = {
        "positive": {
            "X_has_27_distinct_points": bool(len(Xset) == 27),
            "X_internal_contact_count_is_81": bool(len(x_edges) == 81),
            "X_is_6_regular_in_its_unit_graph": bool(all(d == 6 for d in x_deg)),
            "noncollinear_plus_collinear_triples_equals_2925":
                bool(noncollinear_count + len(collinear) == total_X_triples),
            "all_candidates_are_exterior_not_in_X":
                bool(all(rec["point"] not in Xset for rec in candidates_raw)),
            "all_candidates_have_degree_3_or_4":
                bool(set(degrees).issubset({3, 4})),
            "all_candidate_contact_triples_recompute_same_circumcenter":
                bool(all_contact_triples_recompute_center),
            "all_candidate_witnesses_are_contact_triples":
                bool(all_candidate_witnesses_are_contacts),
            "all_witness_triples_circumcenter_equals_candidate":
                bool(all_witness_circumcenters_match),
            "known_P_and_two_rotations_all_found_distinct_with_degree4":
                bool(known_all_found),
            "P_contacts_equal_expected_[4,7,9,18]":
                bool(known_info[0].get("contacts_equal_expected_4_7_9_18", False)),
            "known_four_contact_pair_distances_match_(7-sigma*sqrt33)/6":
                bool(known_pair_matches),
            "known_four_contact_points_pairwise_nonadjacent":
                bool(known_pair_none_unit),
            "degree4_candidate_count_is_3": bool(len(degree4_ids) == 3),
            "no_internal_edges_between_degree4_points":
                bool(edge_type_counts.get("4-4", 0) == 0),
            "pattern_counts_sum_equals_expected":
                bool(all(s["counts_sum_equals_expected"] for s in pattern_stats)),
            "all_emitted_pair_examples_directly_reverified":
                bool(all_pair_examples_direct_verified),
            "all_emitted_triple_examples_directly_reverified":
                bool(all_triple_examples_direct_verified),
            "target_443_examples_found_if_positive":
                bool(target_443["examples_found_when_count_positive"]),
            "target_433_examples_found_if_positive":
                bool(target_433["examples_found_when_count_positive"]),
        },
        "negative": {
            "synthetic_collinear_triple_skipped": bool(synthetic_collinear_skipped),
            "collinear_triples_in_X_count": len(collinear),
            "collinear_triples_in_X_first_examples":
                [list(t) for t in collinear[:5]],
            "nonunit_circumcenter_rejected_control": {
                "ok": bool(nonunit_rejected_ok),
                "example": rejected_example,
            },
            "in_X_unit_circumcenters_excluded_control": {
                "ok": bool(in_X_unit_exclusion_ok),
                "details": in_X_unit_info,
                "in_X_nonunit_centers_excluded_count":
                    len(in_X_other_centers),
            },
            "exterior_degree2_common_neighbor_excluded_control": {
                "ok": bool(deg2_exclusion_ok),
                "example": deg2_control,
                "equilateral_completions_histogram_by_contact_degree":
                    eq_hist_json,
            },
            "rejected_exterior_unique_centers_with_lt3_contacts_count":
                rejected_lt3_count,
        },
    }

    return {
        "sigma": sigma,
        "X_size": nX,
        "X_index_formula": "index = 9*i + 3*j + k for D[i]+vD[j]+T[k]",
        "X_index_to_components_ijk": labels,
        "X_coordinates": X_payload,
        "circumcenter_enumeration": {
            "total_triples": total_X_triples,
            "noncollinear_triples_processed": noncollinear_count,
            "collinear_triples_skipped": len(collinear),
            "distinct_circumcenters": len(centers),
            "exterior_candidates_with_at_least_3_contacts": m,
            "rejected_exterior_unique_centers_with_lt3_contacts":
                rejected_lt3_count,
            "in_X_unique_centers_with_at_least_3_contacts_excluded":
                len(in_X_unit_centers),
            "in_X_unique_centers_with_lt3_contacts_excluded":
                len(in_X_other_centers),
        },
        "degree_X_histogram": degree_hist_json,
        "exterior_candidates": candidates_json,
        "internal_edges": internal_edges_json,
        "internal_edge_type_counts": edge_type_counts,
        "order_28": block_28,
        "order_29": block_29,
        "order_30": block_30,
        "known_four_contact_points": known_info,
        "known_four_contact_pair_distances": known_pair_distances,
        "controls": controls,
    }


# ---------------------------------------------------------------------------
# Entry point: one JSON object on stdout.
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()

    result = {
        "script": "checks/check_circumcenters_30.py",
        "problem_source": "problems/0668/triple.md",
        "field": "Q(sqrt(33))",
        "field_element_json_format":
            "[a_num, a_den, b_num, b_den] means (a_num/a_den) + (b_num/b_den)*sqrt(33)",
        "point_coordinates":
            "x is normalized x_original/sqrt(3), y is original y; both lie in Q(sqrt(33))",
        "distance_metric":
            "squared Euclidean distance = 3*(x1-x2)^2 + (y1-y2)^2; contact iff exactly 1",
        "X_sigma_definition":
            "X_sigma = D + v*D + t*{0,1,exp(sigma*i*pi/3)}, sigma in {+1,-1}; v=(5+i*sqrt(11))/6, t=sqrt(3)*(1-v)",
        "degree_pattern_convention":
            "degree patterns are written descending, e.g. [4,4,3]; internal edge types are '4-3','4-4','3-3'",
        "example_cap_per_pattern_and_edge_count": EXAMPLE_CAP,
        "results": {
            "sigma_plus_1": analyze_sigma(1),
            "sigma_minus_1": analyze_sigma(-1),
        },
    }
    result["elapsed_seconds"] = round(time.perf_counter() - t0, 6)

    sys.stdout.write(json.dumps(result, indent=2, ensure_ascii=True))
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
