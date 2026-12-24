#!/usr/bin/env python3
"""Verificador ciego exacto de los certificados de 28 y 29 puntos de #668.

Aritmetica exacta en Q(sqrt(33)).  Un punto (X,Y) representa
    X/sqrt(3) + i*Y,
donde X,Y pertenecen a Q(sqrt(33)) y se guardan como pares (a,b) = a+b*sqrt(33)
con a,b en Fraction.
"""

from collections import Counter
from fractions import Fraction as F
import hashlib
import json
import sys


# ---------------------------------------------------------------------------
# Q(sqrt(33))
# ---------------------------------------------------------------------------

def fe(a=0, b=0):
    return (F(a), F(b))


QZERO = fe(0, 0)
QONE = fe(1, 0)
THIRD = fe(F(1, 3), 0)


def qadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qneg(x):
    return (-x[0], -x[1])


def qsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qmul(x, y):
    a, b = x
    c, d = y
    return (a * c + 33 * b * d, a * d + b * c)


def qscale(x, k):
    k = k if isinstance(k, F) else F(k)
    return (x[0] * k, x[1] * k)


def qsign(x):
    """Signo exacto de a+b*sqrt(33)."""
    a, b = x
    if b == 0:
        return (a > 0) - (a < 0)
    if a == 0:
        return (b > 0) - (b < 0)
    if a > 0 and b > 0:
        return 1
    if a < 0 and b < 0:
        return -1
    lhs = a * a
    rhs = 33 * b * b
    if a > 0:          # b < 0
        return 1 if lhs > rhs else -1
    else:              # a < 0, b > 0
        return 1 if rhs > lhs else -1


def qgt(x, y):
    return qsign(qsub(x, y)) > 0


def qstr(x):
    a, b = x
    if b == 0:
        return str(a)
    if b == 1:
        return "sqrt(33)" if a == 0 else f"{a}+sqrt(33)"
    if b == -1:
        return "-sqrt(33)" if a == 0 else f"{a}-sqrt(33)"
    if a == 0:
        return f"{b}*sqrt(33)"
    sgn = "+" if b > 0 else "-"
    return f"{a}{sgn}{abs(b)}*sqrt(33)"


# ---------------------------------------------------------------------------
# Puntos y vectores en coordenadas (X,Y) = (X/sqrt(3), Y)
# ---------------------------------------------------------------------------

def padd(p, r):
    return (qadd(p[0], r[0]), qadd(p[1], r[1]))


def pneg(p):
    return (qneg(p[0]), qneg(p[1]))


def psub(p, r):
    return (qadd(p[0], qneg(r[0])), qadd(p[1], qneg(r[1])))


def pscale(p, k):
    return (qscale(p[0], k), qscale(p[1], k))


def psum(pts):
    sx, sy = QZERO, QZERO
    for p in pts:
        sx = qadd(sx, p[0])
        sy = qadd(sy, p[1])
    return (sx, sy)


def centroid(pts):
    return pscale(psum(pts), F(1, len(pts)))


# Giros exactos.  T60 y T120 son multiplicaciones por e^{i*pi/3} y e^{2*i*pi/3}.
def rot60(v):
    x, y = v
    return (qscale(qsub(x, qscale(y, 3)), F(1, 2)),
            qscale(qadd(x, y), F(1, 2)))


def rotm60(v):
    x, y = v
    return (qscale(qadd(x, qscale(y, 3)), F(1, 2)),
            qscale(qsub(y, x), F(1, 2)))


def rot120(v):
    x, y = v
    return (qscale(qneg(qadd(x, qscale(y, 3))), F(1, 2)),
            qscale(qsub(x, y), F(1, 2)))


def rot120_pow(v, k):
    cur = v
    for _ in range(k % 3):
        cur = rot120(cur)
    return cur


def rotate120_about(p, center, turns=1):
    return padd(center, rot120_pow(psub(p, center), turns))


def rotate60_about(p, center):
    return padd(center, rot60(psub(p, center)))


def dist2(p, r):
    """Distancia euclidea al cuadrado, en Q(sqrt(33))."""
    dx = qsub(p[0], r[0])
    dy = qsub(p[1], r[1])
    return qadd(qscale(qmul(dx, dx), F(1, 3)), qmul(dy, dy))


def is_contact(p, r):
    return dist2(p, r) == QONE


def vdot(u, v):
    """Producto escalar real de dos vectores (X/sqrt(3),Y)."""
    return qadd(qscale(qmul(u[0], v[0]), F(1, 3)), qmul(u[1], v[1]))


def vcross_num(u, v):
    """Numerador de u_x*v_y-u_y*v_x; su signo es el del producto cruz."""
    return qsub(qmul(u[0], v[1]), qmul(u[1], v[0]))


# ---------------------------------------------------------------------------
# Construcciones del texto
# ---------------------------------------------------------------------------

def D_pts():
    # {0, (sqrt(3)+i)/2, (sqrt(3)-i)/2}
    return [
        (fe(0), fe(0)),
        (fe(F(3, 2)), fe(F(1, 2))),
        (fe(F(3, 2)), fe(F(-1, 2))),
    ]


def W_pts():
    # {0} union {e^{i(pi/6+k*pi/3)} : 0<=k<6}
    return [
        (fe(0), fe(0)),
        (fe(F(3, 2)), fe(F(1, 2))),
        (fe(0), fe(1)),
        (fe(F(-3, 2)), fe(F(1, 2))),
        (fe(F(-3, 2)), fe(F(-1, 2))),
        (fe(0), fe(-1)),
        (fe(F(3, 2)), fe(F(-1, 2))),
    ]


def ZD_pts():
    # z * {+sqrt(3)/2, -sqrt(3)/2, +i/2, -i/2}, z=(-5+i*sqrt(11))/6
    return [
        (fe(F(-5, 4)), fe(0, F(1, 12))),
        (fe(F(5, 4)), fe(0, F(-1, 12))),
        (fe(0, F(-1, 12)), fe(F(-5, 12))),
        (fe(0, F(1, 12)), fe(F(5, 12))),
    ]


def wheel_points():
    return [padd(w, zd) for w in W_pts() for zd in ZD_pts()]


def vD_pts():
    # v * D con v=(5+i*sqrt(11))/6
    return [
        (fe(0), fe(0)),
        (fe(F(5, 4), F(-1, 12)), fe(F(5, 12), F(1, 12))),
        (fe(F(5, 4), F(1, 12)), fe(F(-5, 12), F(1, 12))),
    ]


# t = exp(i*(theta/2-pi/2)) = 1/(2*sqrt(3)) - i*sqrt(33)/6
T_PT = (fe(F(1, 2)), fe(0, F(-1, 6)))


def tT_pts(sigma):
    if sigma == 1:
        # t*exp(+i*pi/3)
        tsigma = (fe(F(1, 4), F(1, 4)), fe(F(1, 4), F(-1, 12)))
    elif sigma == -1:
        # t*exp(-i*pi/3)
        tsigma = (fe(F(1, 4), F(-1, 4)), fe(F(-1, 4), F(-1, 12)))
    else:
        raise ValueError("sigma debe ser +1 o -1")
    return [(fe(0), fe(0)), T_PT, tsigma]


def triple_X(sigma, v_one=False):
    D = D_pts()
    vD = D if v_one else vD_pts()
    tT = tT_pts(sigma)
    return [padd(padd(d, vd), tt) for d in D for vd in vD for tt in tT]


def M_formula(sigma):
    # M = (1+v)/sqrt(3) + t*(1+exp(sigma*i*pi/3))/3
    first = (fe(F(11, 6)), fe(0, F(1, 18)))
    tT = tT_pts(sigma)
    return padd(first, pscale(padd(tT[1], tT[2]), F(1, 3)))


P0_POINT = (fe(3), fe(0))  # P = sqrt(3)


# ---------------------------------------------------------------------------
# Analisis de contactos e invariantes
# ---------------------------------------------------------------------------

def contact_graph(pts):
    n = len(pts)
    adj = [set() for _ in range(n)]
    edges = []
    for i in range(n):
        for j in range(i + 1, n):
            if is_contact(pts[i], pts[j]):
                adj[i].add(j)
                adj[j].add(i)
                edges.append((i, j))
    return adj, edges


def degree_counter(adj):
    return Counter(len(s) for s in adj)


def hist_json(cnt):
    return {str(k): int(cnt[k]) for k in sorted(cnt)}


def distance_counter(pts):
    cnt = Counter()
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            cnt[dist2(pts[i], pts[j])] += 1
    return cnt


def counter_digest(cnt):
    items = []
    for (a, b), mult in cnt.items():
        items.append([str(a), str(b), int(mult)])
    items.sort()
    raw = json.dumps(items, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()[:16]


def triangle_list(adj):
    n = len(adj)
    tris = []
    for i in range(n):
        for j in sorted(k for k in adj[i] if k > i):
            for k in sorted(x for x in (adj[i] & adj[j]) if x > j):
                tris.append((i, j, k))
    return tris


def in_sector(ref, w):
    """True si el angulo CCW de ref a w esta en [0,120 grados)."""
    cr = qsign(vcross_num(ref, w))
    dt = vdot(ref, w)
    if cr > 0:
        # ambos tienen longitud 1/sqrt(3): 3*dot = cos(delta)
        return qgt(qscale(dt, 3), fe(F(-1, 2)))
    if cr == 0:
        return qsign(dt) > 0
    return False


def canon_mod120(ref, w):
    cur = w
    hits = []
    for k in range(3):
        if in_sector(ref, cur):
            hits.append((k, cur))
        cur = rot120(cur)
    if len(hits) != 1:
        raise ValueError(f"representantes en sector: {len(hits)}")
    return hits[0][1]


def orientation_invariant(pts, adj=None):
    """Brechas de las tres orientaciones de los 27 triangulos unitarios.

    Devuelve, entre otros datos, el multiconjunto exacto de cos(brecha)
    (las brechas suman 120 grados) y el componente c<60 / c>60.
    """
    if adj is None:
        adj, _ = contact_graph(pts)
    tris = triangle_list(adj)
    if not tris:
        raise ValueError("no hay triangulos unitarios")
    radials = []
    for i, j, k in tris:
        m = pscale(padd(padd(pts[i], pts[j]), pts[k]), F(1, 3))
        radials.append(psub(m, pts[i]))  # vector vertice -> centro
    norm_ok = all(vdot(r, r) == THIRD for r in radials)

    ref = radials[0]
    classes = Counter(canon_mod120(ref, r) for r in radials)
    if len(classes) != 3:
        raise ValueError(f"clases de orientacion: {len(classes)}")
    others = [v for v in classes if v != ref]
    if len(others) != 2:
        raise ValueError("se esperaban dos clases aparte de la de referencia")

    a, b = others
    s = qsign(vcross_num(a, b))
    if s > 0:
        small, large = a, b
    elif s < 0:
        small, large = b, a
    else:
        raise ValueError("clases de orientacion colineales")

    gap_cos = [
        qscale(vdot(ref, small), 3),
        qscale(vdot(small, large), 3),
        qscale(vdot(large, rot120(ref)), 3),
    ]
    signs = [qsign(qsub(c, fe(F(1, 2)))) for c in gap_cos]
    if any(s == 0 for s in signs):
        component = "c=60"
    elif all(s > 0 for s in signs):
        component = "c<60"
    else:
        component = "c>60"

    return {
        "triangle_count": len(tris),
        "orientation_class_counts": sorted(int(v) for v in classes.values()),
        "radial_norm_ok": bool(norm_ok),
        "gap_cos_counter": Counter(gap_cos),
        "gap_cos_multi": sorted(qstr(c) for c in gap_cos),
        "component": component,
    }


EXPECTED_PLUS_GAPS = Counter([
    fe(F(5, 6)),
    fe(F(1, 4), F(1, 12)),
    fe(F(1, 4), F(1, 12)),
])
EXPECTED_MINUS_GAPS = Counter([
    fe(0, F(1, 6)),
    fe(0, F(1, 6)),
    fe(F(-5, 12), F(1, 12)),
])


# ---------------------------------------------------------------------------
# Ejecucion
# ---------------------------------------------------------------------------

def run():
    checks = {}

    def ck(name, cond):
        val = bool(cond)
        if name in checks:
            raise ValueError(f"check duplicado: {name}")
        checks[name] = val
        return val

    # ------------------------------------------------------------------ rueda 28
    wheel_pts = wheel_points()
    ck("order28.wheel.n28", len(wheel_pts) == 28)
    ck("order28.wheel.injective", len(set(wheel_pts)) == 28)
    w_adj, w_edges = contact_graph(wheel_pts)
    w_deg = degree_counter(w_adj)
    w_dist = distance_counter(wheel_pts)
    ck("order28.wheel.unit_pairs_85", len(w_edges) == 85)
    ck("order28.wheel.no_degree4", 4 not in w_deg)
    ck("order28.wheel.min_degree_ge5", min(w_deg) >= 5)
    ck("order28.wheel.degree_sum", sum(k * v for k, v in w_deg.items()) == 2 * len(w_edges))

    wheel_info = {
        "name": "rueda_28: W + zD",
        "n": 28,
        "injective": len(set(wheel_pts)) == 28,
        "unit_pairs": len(w_edges),
        "expected_unit_pairs": 85,
        "degree_hist": hist_json(w_deg),
        "min_degree": min(w_deg),
        "max_degree": max(w_deg),
        "has_degree_4": 4 in w_deg,
        "distance_digest": counter_digest(w_dist),
    }

    # --------------------------------------------------------- nucleos triples 27
    triples = {}
    for sigma in (1, -1):
        tag = "plus" if sigma == 1 else "minus"
        X = triple_X(sigma)
        ck(f"kernel_{tag}.n27", len(X) == 27)
        ck(f"kernel_{tag}.injective", len(set(X)) == 27)
        adjX, edgesX = contact_graph(X)
        degX = degree_counter(adjX)
        ck(f"kernel_{tag}.unit_pairs_81", len(edgesX) == 81)
        ck(f"kernel_{tag}.regular_degree6", degX == Counter({6: 27}))

        ori = orientation_invariant(X, adjX)
        ck(f"kernel_{tag}.triangles_27", ori["triangle_count"] == 27)
        ck(f"kernel_{tag}.orientation_classes_9_9_9", ori["orientation_class_counts"] == [9, 9, 9])
        ck(f"kernel_{tag}.radial_norm_1_over_sqrt3", ori["radial_norm_ok"])
        expected_gaps = EXPECTED_PLUS_GAPS if sigma == 1 else EXPECTED_MINUS_GAPS
        gaps_match = (ori["gap_cos_counter"] == expected_gaps)
        ck(f"kernel_{tag}.gap_cosines_match_text", gaps_match)
        expected_component = "c<60" if sigma == 1 else "c>60"
        ck(f"kernel_{tag}.component_matches_text", ori["component"] == expected_component)

        M = centroid(X)
        ck(f"kernel_{tag}.centroid_matches_text_formula", M == M_formula(sigma))
        rotated_X = set(rotate120_about(p, M, 1) for p in X)
        ck(f"kernel_{tag}.invariant_under_rot120_about_M", rotated_X == set(X))

        exts = [
            P0_POINT,
            rotate120_about(P0_POINT, M, 1),
            rotate120_about(P0_POINT, M, 2),
        ]
        Xset = set(X)
        ck(f"kernel_{tag}.three_extensions_distinct", len(set(exts)) == 3)
        for ei, e in enumerate(exts):
            ck(f"kernel_{tag}.ext{ei}_outside_kernel", e not in Xset)
            nc = sum(1 for x in X if is_contact(e, x))
            ck(f"kernel_{tag}.ext{ei}_has_4_contacts", nc == 4)
        for a in range(3):
            for b in range(a + 1, 3):
                ck(f"kernel_{tag}.ext{a}_ext{b}_nonadjacent",
                   not is_contact(exts[a], exts[b]))

        dist_cnt = distance_counter(X)
        base_info = {
            "n": 27,
            "injective": len(set(X)) == 27,
            "unit_pairs": len(edgesX),
            "degree_hist": hist_json(degX),
            "distance_digest": counter_digest(dist_cnt),
            "orientation_invariant": {
                "triangle_count": ori["triangle_count"],
                "orientation_class_counts": ori["orientation_class_counts"],
                "gap_cosines_multiset": ori["gap_cos_multi"],
                "component": ori["component"],
                "radial_norm_ok": ori["radial_norm_ok"],
                "matches_expected_gap_cosines": gaps_match,
            },
        }
        triples[sigma] = {
            "tag": tag,
            "X": X,
            "adj": adjX,
            "edges": edgesX,
            "deg": degX,
            "exts": exts,
            "M": M,
            "ori": ori,
            "dist": dist_cnt,
            "base_info": base_info,
        }

    # --------------------------------------------------- certificados 28 triples
    certs28 = [wheel_info]
    triple_cert28_deg = {}
    for sigma in (1, -1):
        d = triples[sigma]
        X = d["X"]
        P0 = d["exts"][0]
        pts = X + [P0]
        inj = len(set(pts)) == 28
        adj, edges = contact_graph(pts)
        deg = degree_counter(adj)
        deg4_idx = [i for i in range(len(pts)) if len(adj[i]) == 4]
        dc = distance_counter(pts)

        ck(f"order28.triple_{d['tag']}.n28_injective", len(pts) == 28 and inj)
        ck(f"order28.triple_{d['tag']}.unit_pairs_85", len(edges) == 85)
        ck(f"order28.triple_{d['tag']}.degree_hist_4_6_7",
           deg == Counter({4: 1, 6: 23, 7: 4}))
        ck(f"order28.triple_{d['tag']}.unique_deg4_is_added", deg4_idx == [27])
        ck(f"order28.triple_{d['tag']}.degree_sum",
           sum(k * v for k, v in deg.items()) == 2 * len(edges))

        triple_cert28_deg[sigma] = deg
        certs28.append({
            "name": f"triple_{d['tag']}_28: X_{d['tag']} + P0",
            "n": 28,
            "injective": inj,
            "unit_pairs": len(edges),
            "expected_unit_pairs": 85,
            "degree_hist": hist_json(deg),
            "degree4_indices": deg4_idx,
            "unique_low_degree_vertex_is_added": deg4_idx == [27],
            "full_distance_digest": counter_digest(dc),
            "kernel_after_removing_degree4": d["base_info"],
        })

    ck("order28.exactly_three_certificates", len(certs28) == 3)

    # --------------------------------------------------- certificados 29 triples
    certs29 = []
    triple_cert29_deg = {}
    pair_choice_ok = {}
    for sigma in (1, -1):
        d = triples[sigma]
        X = d["X"]
        P0, P1, P2 = d["exts"]
        pts = X + [P0, P1]
        inj = len(set(pts)) == 29
        adj, edges = contact_graph(pts)
        deg = degree_counter(adj)
        deg4_idx = [i for i in range(len(pts)) if len(adj[i]) == 4]
        dc = distance_counter(pts)

        ck(f"order29.triple_{d['tag']}.n29_injective", len(pts) == 29 and inj)
        ck(f"order29.triple_{d['tag']}.unit_pairs_89", len(edges) == 89)
        ck(f"order29.triple_{d['tag']}.exactly_two_deg4_added", deg4_idx == [27, 28])
        ck(f"order29.triple_{d['tag']}.old_degrees_ge6",
           all(len(adj[i]) >= 6 for i in range(27)))
        ck(f"order29.triple_{d['tag']}.degree_sum",
           sum(k * v for k, v in deg.items()) == 2 * len(edges))
        ck(f"order29.triple_{d['tag']}.extensions_nonadjacent",
           not is_contact(P0, P1))

        # Las tres elecciones de dos extensiones deben ser validas.
        ok_pairs = 0
        for ia, ib in ((0, 1), (1, 2), (2, 0)):
            q = X + [d["exts"][ia], d["exts"][ib]]
            qadj, qedges = contact_graph(q)
            qdeg4 = [i for i in range(len(q)) if len(qadj[i]) == 4]
            if len(set(q)) == 29 and len(qedges) == 89 and qdeg4 == [27, 28]:
                ok_pairs += 1
        pair_choice_ok[sigma] = ok_pairs
        ck(f"order29.triple_{d['tag']}.all_three_pairs_valid", ok_pairs == 3)

        triple_cert29_deg[sigma] = deg
        certs29.append({
            "name": f"triple_{d['tag']}_29: X_{d['tag']} + P0 + P1",
            "n": 29,
            "injective": inj,
            "unit_pairs": len(edges),
            "expected_unit_pairs": 89,
            "degree_hist": hist_json(deg),
            "degree4_indices": deg4_idx,
            "two_low_degree_vertices_are_added": deg4_idx == [27, 28],
            "old_degrees_ge6": all(len(adj[i]) >= 6 for i in range(27)),
            "all_three_extension_pairs_valid": ok_pairs == 3,
            "full_distance_digest": counter_digest(dc),
            "kernel_after_removing_degree4": d["base_info"],
        })

    ck("order29.exactly_two_certificates", len(certs29) == 2)

    # ------------------------------------------------------------ separacion
    plus = triples[1]
    minus = triples[-1]
    gap_plus = plus["ori"]["gap_cos_counter"]
    gap_minus = minus["ori"]["gap_cos_counter"]
    comp_plus = plus["ori"]["component"]
    comp_minus = minus["ori"]["component"]

    # Los dos nucleos son homometricos: su multiconjunto de distancias coincide.
    kernels_homometric = (plus["dist"] == minus["dist"])
    ck("homometry.kernel_distance_multisets_equal", kernels_homometric)

    deg28_plus = triple_cert28_deg[1]
    deg28_minus = triple_cert28_deg[-1]
    wheel_sep_plus = (w_deg != deg28_plus)
    wheel_sep_minus = (w_deg != deg28_minus)
    gaps_separate = (gap_plus != gap_minus) and (comp_plus != comp_minus)
    all28_separated = (
        (4 not in w_deg)
        and wheel_sep_plus
        and wheel_sep_minus
        and gaps_separate
        and comp_plus == "c<60"
        and comp_minus == "c>60"
    )
    all29_separated = gaps_separate and comp_plus != comp_minus
    ck("order28.three_classes_separated", all28_separated)
    ck("order29.two_classes_separated", all29_separated)

    sep28 = {
        "wheel_has_degree4": 4 in w_deg,
        "triple_plus_has_unique_degree4": deg28_plus.get(4, 0) == 1,
        "triple_minus_has_unique_degree4": deg28_minus.get(4, 0) == 1,
        "wheel_vs_plus_degree_hist_distinct": wheel_sep_plus,
        "wheel_vs_minus_degree_hist_distinct": wheel_sep_minus,
        "plus_kernel_component": comp_plus,
        "minus_kernel_component": comp_minus,
        "plus_minus_kernel_gap_cosines_distinct": gap_plus != gap_minus,
        "plus_minus_kernel_distance_multisets_equal_homometric": kernels_homometric,
        "three_classes_separated": all28_separated,
    }
    sep29 = {
        "plus_kernel_component": comp_plus,
        "minus_kernel_component": comp_minus,
        "plus_minus_kernel_gap_cosines_distinct": gap_plus != gap_minus,
        "plus_minus_kernel_distance_multisets_equal_homometric": kernels_homometric,
        "two_classes_separated": all29_separated,
    }

    # ------------------------------------------------------ controles negativos
    # 1) Construccion degenerada: v=1 iguala las orientaciones de D y vD.
    Xbad = triple_X(1, v_one=True)
    bad_unique = len(set(Xbad))
    ck("negative.degenerate_equal_orientations.enumerated_27", len(Xbad) == 27)
    ck("negative.degenerate_equal_orientations.rejected", bad_unique < 27)

    # 2) Giro incorrecto de 60 grados alrededor del centroide (debia ser 120).
    wrong_rot = {}
    for sigma in (1, -1):
        d = triples[sigma]
        qbad = rotate60_about(P0_POINT, d["M"])
        in_kernel = qbad in set(d["X"])
        contacts_kernel = sum(1 for x in d["X"] if is_contact(qbad, x))
        equals_p0 = (qbad == P0_POINT)
        contacts_p0 = is_contact(qbad, P0_POINT)
        valid_extension = (
            (not in_kernel)
            and (not equals_p0)
            and contacts_kernel == 4
            and (not contacts_p0)
        )
        ck(f"negative.wrong_rotation_60.{d['tag']}.rejected", not valid_extension)
        wrong_rot[d["tag"]] = {
            "in_kernel": in_kernel,
            "contacts_with_kernel": contacts_kernel,
            "equals_P0": equals_p0,
            "contact_with_P0": contacts_p0,
            "valid_second_extension": valid_extension,
            "rejected": not valid_extension,
        }

    # 3) Giro incorrecto de los radios de la rueda: signos alternados +60/-60.
    start_spoke = (fe(F(3, 2)), fe(F(1, 2)))
    spokes = [start_spoke]
    cur = start_spoke
    sense = 1
    for _ in range(5):
        cur = rot60(cur) if sense == 1 else rotm60(cur)
        spokes.append(cur)
        sense = -sense
    unique_spokes = len(set(spokes))
    ck("negative.wheel_alternating_spoke_turns.rejected", unique_spokes < 6)

    # --------------------------------------------------------------- resultado
    failed = [name for name, passed in checks.items() if not passed]
    ok = len(failed) == 0

    def cert_count_valid(certs, expected, need_kernel=False):
        out = 0
        for c in certs:
            good = c["injective"] and c["unit_pairs"] == c["expected_unit_pairs"]
            if need_kernel:
                k = c["kernel_after_removing_degree4"]
                good = good and k["injective"] and k["unit_pairs"] == 81
            if good:
                out += 1
        return out if out == expected else out

    result = {
        "ok": ok,
        "field": "Q(sqrt(33))",
        "coordinates": "un punto (X,Y) representa X/sqrt(3) + i*Y, con X,Y en Q(sqrt(33))",
        "checks": {
            "total": len(checks),
            "passed": len(checks) - len(failed),
            "failed": failed,
        },
        "order_28": {
            "expected_certificates": 3,
            "verified_certificates": cert_count_valid(certs28, 3, need_kernel=False),
            "certificates": certs28,
            "separation": sep28,
        },
        "order_29": {
            "expected_certificates": 2,
            "verified_certificates": cert_count_valid(certs29, 2, need_kernel=True),
            "extension_pair_choices_valid_per_form": {
                "plus": pair_choice_ok[1],
                "minus": pair_choice_ok[-1],
            },
            "certificates": certs29,
            "separation": sep29,
        },
        "negative_controls": {
            "degenerate_equal_factor_orientations": {
                "construction": "X con v=1 en D + vD + tT_plus",
                "enumerated": len(Xbad),
                "unique_points": bad_unique,
                "injective": bad_unique == len(Xbad),
                "rejected": bad_unique < len(Xbad),
            },
            "wrong_rotation_60_about_centroid": wrong_rot,
            "wheel_alternating_spoke_turns": {
                "construction": "giros sucesivos +60/-60 alternados",
                "unique_rim_vertices": unique_spokes,
                "expected_rim_vertices": 6,
                "injective_rim": unique_spokes == 6,
                "rejected": unique_spokes < 6,
            },
        },
        "conclusion": {
            "three_28_certificates_verified": (
                ok
                and len(certs28) == 3
                and all(c["injective"] and c["unit_pairs"] == 85 for c in certs28)
            ),
            "two_29_certificates_verified": (
                ok
                and len(certs29) == 2
                and all(c["injective"] and c["unit_pairs"] == 89 for c in certs29)
            ),
            "kernels_homometric_but_separated_by_orientation_gaps": kernels_homometric and gaps_separate,
        },
    }
    return result


if __name__ == "__main__":
    try:
        out = run()
    except Exception as exc:  # garantiza JSON tambien ante un fallo interno
        out = {"ok": False, "error": f"{type(exc).__name__}: {exc}"}
    print(json.dumps(out, ensure_ascii=False, indent=2))
