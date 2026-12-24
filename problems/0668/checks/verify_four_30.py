#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Verificador ciego de los cuatro conjuntos de 30 puntos de #668.

Solo usa la biblioteca estandar de Python. No lee otros archivos, no ejecuta
procesos externos y no modifica nada.

Aritmetica exacta en Z[sqrt(33)]:
  - Un escalar a+b*sqrt(33) se representa por el par (a,b) de enteros.
  - Un punto (x,y) se representa por la tupla (xa,xb,ya,yb), es decir
        x = xa + xb*sqrt(33),  y = ya + yb*sqrt(33).
  - La distancia cuadrada es (3*dx^2 + dy^2)/1296.
    Su numerador 3*dx^2+dy^2 se guarda como par (a,b) que significa
    a+b*sqrt(33) (denominador comun 1296).
  - Un contacto es una distancia cuadrada exactamente igual a 1, es decir
    numerador igual a (1296,0).

Los puntos de X se indexan en base 0 mediante 9*i+3*j+k, con i,j,k en {0,1,2}.
En cada conjunto de 30 puntos:
    indices 0..26 -> X
    indices 27,28,29 -> P,Q,w  o  P,Q,R (R es el otro punto de la orbita de P).
"""

from collections import Counter
from itertools import combinations
import json
import sys


S2 = 33
DEN = 1296
UNIT_NUM = (1296, 0)

# ---------------------------------------------------------------------------
# Aritmetica exacta de puntos y distancias
# ---------------------------------------------------------------------------


def padd(p, q):
    return (p[0] + q[0], p[1] + q[1], p[2] + q[2], p[3] + q[3])


def psub(p, q):
    return (p[0] - q[0], p[1] - q[1], p[2] - q[2], p[3] - q[3])


def pneg(p):
    return (-p[0], -p[1], -p[2], -p[3])


def dist2_num(p, q):
    """Numerador (a,b) de la distancia cuadrada: (a+b*sqrt(33))/1296."""
    dxa = p[0] - q[0]
    dxb = p[1] - q[1]
    dya = p[2] - q[2]
    dyb = p[3] - q[3]
    # 3*(dxa+dxb*s)^2 + (dya+dyb*s)^2, con s^2 = 33
    a = 3 * (dxa * dxa + S2 * dxb * dxb) + (dya * dya + S2 * dyb * dyb)
    b = 6 * dxa * dxb + 2 * dya * dyb
    return (a, b)


def is_contact(p, q):
    return dist2_num(p, q) == UNIT_NUM


def half_int(n):
    if n % 2 != 0:
        raise ValueError("mitad no entera en el giro: %d" % n)
    return n // 2


def rot120(p, g):
    """
    Giro de 120 grados alrededor de g en la metrica 3*dx^2+dy^2.

    En coordenadas (x,y):
        x' = -(dx+dy)/2
        y' =  (3*dx-dy)/2
    donde (dx,dy) = p-g. Se aplica exactamente en Z[sqrt(33)].
    """
    dxa = p[0] - g[0]
    dxb = p[1] - g[1]
    dya = p[2] - g[2]
    dyb = p[3] - g[3]

    nxa = -(dxa + dya)
    nxb = -(dxb + dyb)
    nya = 3 * dxa - dya
    nyb = 3 * dxb - dyb

    return (
        g[0] + half_int(nxa),
        g[1] + half_int(nxb),
        g[2] + half_int(nya),
        g[3] + half_int(nyb),
    )


# ---------------------------------------------------------------------------
# Construccion de X y utilidades de grafos / invariantes
# ---------------------------------------------------------------------------


def build_X(sigma):
    A = [
        (0, 0, 0, 0),
        (18, 0, 18, 0),
        (18, 0, -18, 0),
    ]
    B = [
        (0, 0, 0, 0),
        (15, -1, 15, 3),
        (15, 1, -15, 3),
    ]
    C = [
        (0, 0, 0, 0),
        (6, 0, 0, -6),
        (3, 3 * sigma, 9 * sigma, -3),
    ]

    X = [None] * 27
    for i in range(3):
        for j in range(3):
            for k in range(3):
                idx = 9 * i + 3 * j + k
                X[idx] = padd(padd(A[i], B[j]), C[k])
    return X, A, B, C


def x_label(idx):
    i = idx // 9
    j = (idx // 3) % 3
    k = idx % 3
    return "X(%d,%d,%d)" % (i, j, k)


def pjson(p):
    return {"x": [p[0], p[1]], "y": [p[2], p[3]]}


def build_graph(points):
    n = len(points)
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if is_contact(points[i], points[j]):
                adj[i].add(j)
                adj[j].add(i)
    return adj


def distance_hist(points):
    c = Counter()
    n = len(points)
    for i in range(n):
        for j in range(i + 1, n):
            c[dist2_num(points[i], points[j])] += 1
    return c


def vertex_profiles(points):
    """Multiset de perfiles exactos de distancias por vertice."""
    n = len(points)
    c = Counter()
    for i in range(n):
        row = Counter(
            dist2_num(points[i], points[j]) for j in range(n) if j != i
        )
        prof = tuple(sorted(row.items()))
        c[prof] += 1
    return c


def wl_invariant(points):
    """
    Refinamiento tipo Weisfeiler-Lehman sobre la matriz completa de distancias
    cuadradas exactas. Devuelve el vector canonico de tamanos de clases.
    """
    n = len(points)
    D = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            d = dist2_num(points[i], points[j])
            D[i][j] = d
            D[j][i] = d

    def compress(vals):
        uniq = sorted(set(vals))
        mp = {v: idx for idx, v in enumerate(uniq)}
        return [mp[v] for v in vals]

    raw = [
        tuple(sorted(D[i][j] for j in range(n) if j != i))
        for i in range(n)
    ]
    colors = compress(raw)
    prev_classes = len(set(colors))

    for _ in range(n):
        new_raw = []
        for i in range(n):
            neigh = tuple(
                sorted((D[i][j], colors[j]) for j in range(n) if j != i)
            )
            new_raw.append((colors[i], neigh))
        new_colors = compress(new_raw)
        colors = new_colors
        k = len(set(colors))
        if k == prev_classes:
            break
        prev_classes = k

    if not colors:
        return []
    k = max(colors) + 1
    cnt = Counter(colors)
    return [int(cnt[c]) for c in range(k)]


def serialize_dist_hist(h):
    return [
        [int(d[0]), int(d[1]), int(c)]
        for d, c in sorted(h.items(), key=lambda kv: (kv[0][0], kv[0][1]))
    ]


def serialize_profile(prof):
    return [[int(d[0]), int(d[1]), int(c)] for d, c in prof]


def build_set_record(name, points, labels):
    n = len(points)
    adj = build_graph(points)
    deg = [len(a) for a in adj]
    deg_hist = Counter(deg)
    dist_hist = distance_hist(points)
    profiles = vertex_profiles(points)
    wl = wl_invariant(points)

    rec = {
        "nombre": name,
        "n_puntos": n,
        "puntos_unicos": bool(len(set(points)) == n),
        "etiquetas": list(labels),
        "grados": [int(d) for d in deg],
        "histograma_grados": {
            str(d): int(deg_hist[d]) for d in sorted(deg_hist)
        },
        "numero_contactos": int(sum(deg) // 2),
        "adyacencia": [sorted(int(x) for x in a) for a in adj],
        "histograma_distancias_exactas": serialize_dist_hist(dist_hist),
    }
    inv = {
        "deg_hist": deg_hist,
        "dist_hist": dist_hist,
        "profiles": profiles,
        "wl": wl,
        "adj": adj,
        "deg": deg,
        "points": points,
    }
    return rec, inv


def first_count_difference(ca, cb):
    keys = sorted(set(ca.keys()) | set(cb.keys()))
    for k in keys:
        va = int(ca.get(k, 0))
        vb = int(cb.get(k, 0))
        if va != vb:
            return k, va, vb
    return None


def find_pair_witness(name_a, inv_a, name_b, inv_b):
    if inv_a["deg_hist"] != inv_b["deg_hist"]:
        key, va, vb = first_count_difference(
            inv_a["deg_hist"], inv_b["deg_hist"]
        )
        return {
            "conjunto_A": name_a,
            "conjunto_B": name_b,
            "distinguidos": True,
            "tipo_testigo": "histograma_grados",
            "testigo": {"grado": int(key)},
            "valores": {name_a: va, name_b: vb},
        }

    if inv_a["dist_hist"] != inv_b["dist_hist"]:
        key, va, vb = first_count_difference(
            inv_a["dist_hist"], inv_b["dist_hist"]
        )
        return {
            "conjunto_A": name_a,
            "conjunto_B": name_b,
            "distinguidos": True,
            "tipo_testigo": "distancia_cuadrada_exacta",
            "testigo": {
                "numerador": [int(key[0]), int(key[1])],
                "denominador": DEN,
                "significado": "(a+b*sqrt(33))/1296",
            },
            "valores": {name_a: va, name_b: vb},
        }

    if inv_a["profiles"] != inv_b["profiles"]:
        key, va, vb = first_count_difference(
            inv_a["profiles"], inv_b["profiles"]
        )
        return {
            "conjunto_A": name_a,
            "conjunto_B": name_b,
            "distinguidos": True,
            "tipo_testigo": "perfil_exacto_distancias_por_vertice",
            "testigo": {"perfil": serialize_profile(key)},
            "valores": {name_a: va, name_b: vb},
        }

    if inv_a["wl"] != inv_b["wl"]:
        return {
            "conjunto_A": name_a,
            "conjunto_B": name_b,
            "distinguidos": True,
            "tipo_testigo": "refinamiento_WL_por_distancias_exactas",
            "testigo": {
                "descripcion": "vector de tamanos de clases de color"
            },
            "valores": {
                name_a: inv_a["wl"],
                name_b: inv_b["wl"],
            },
        }

    return {
        "conjunto_A": name_a,
        "conjunto_B": name_b,
        "distinguidos": False,
        "tipo_testigo": None,
        "testigo": None,
        "valores": {},
    }


# ---------------------------------------------------------------------------
# Analisis de un signo sigma
# ---------------------------------------------------------------------------


def analyze_sigma(sigma):
    X, A, B, C = build_X(sigma)

    x_index = {}
    duplicate_x = False
    for idx, p in enumerate(X):
        if p in x_index:
            duplicate_x = True
        else:
            x_index[p] = idx
    x_unique = (not duplicate_x) and (len(set(X)) == 27)
    X_set = set(X)

    # Centroide de X
    sums = [sum(p[c] for p in X) for c in range(4)]
    div_ok = all(v % 27 == 0 for v in sums)
    G_calc = tuple(v // 27 for v in sums) if div_ok else None
    G_expected = (25, sigma, 3 * sigma, -1)
    centroid_ok = (G_calc == G_expected)
    G = G_calc if G_calc is not None else G_expected

    # Invariancia de X bajo el giro de 120 grados alrededor de G
    try:
        rot_image = set(rot120(p, G) for p in X)
        rot_ok = (rot_image == X_set)
    except Exception:
        rot_ok = False

    # Puntos extra
    P = (36, 0, 0, 0)
    Q = (21, sigma, 21 * sigma, -3)
    w = (36, 0, 36 * sigma, 0)

    P_in_X = P in x_index
    Q_in_X = Q in x_index
    w_in_X = w in x_index
    PQw_distinct = (len({P, Q, w}) == 3)
    PQw_disjoint_X = (not P_in_X) and (not Q_in_X) and (not w_in_X)

    # Orbita de P por giros de 120 grados alrededor de G
    orbit = []
    orbit_closed = False
    try:
        p1 = rot120(P, G)
        p2 = rot120(p1, G)
        orbit = [P, p1, p2]
        orbit_closed = (rot120(p2, G) == P)
    except Exception:
        orbit = [P]

    orbit_set = set(orbit)
    orbit_distinct = (len(orbit) == 3 and len(orbit_set) == 3)
    orbit_has_P = P in orbit_set
    orbit_has_Q = Q in orbit_set
    orbit_disjoint_X = all(p not in X_set for p in orbit_set)

    extras_orbit = [p for p in orbit if p != P and p != Q]
    if len(extras_orbit) == 1:
        R = extras_orbit[0]
    elif len(orbit) >= 3:
        R = orbit[2]
    else:
        R = P

    R_in_X = R in x_index

    # Contactos con X
    def contacts_with_X(z):
        return [i for i, p in enumerate(X) if is_contact(z, p)]

    PX = contacts_with_X(P)
    QX = contacts_with_X(Q)
    wX = contacts_with_X(w)
    RX = contacts_with_X(R)

    P_Q = is_contact(P, Q)
    P_w = is_contact(P, w)
    Q_w = is_contact(Q, w)
    P_R = is_contact(P, R)
    Q_R = is_contact(Q, R)

    # r = P+Q-w y su papel como otro vecino comun de P y Q
    r_pt = psub(padd(P, Q), w)
    ridx = x_index.get(r_pt)
    r_in_X = ridx is not None
    r_contact_P = is_contact(r_pt, P)
    r_contact_Q = is_contact(r_pt, Q)

    labels_X = [x_label(i) for i in range(27)]

    # Conjunto 1: X + {P,Q,w}
    name_pqw = "sigma_%+d_X_mas_P_Q_w" % sigma
    labels_pqw = labels_X + ["P", "Q", "w"]
    pts_pqw = X + [P, Q, w]
    rec_pqw, inv_pqw = build_set_record(name_pqw, pts_pqw, labels_pqw)
    adj_pqw = inv_pqw["adj"]
    if len(adj_pqw) == 30:
        common_30 = sorted(int(x) for x in (adj_pqw[27] & adj_pqw[28]))
    else:
        common_30 = []
    common_X = sorted(set(PX) & set(QX))

    expected_common_30 = sorted({ridx, 29}) if ridx is not None else None
    other_common_ok = bool(
        r_in_X
        and r_contact_P
        and r_contact_Q
        and P_w
        and Q_w
        and expected_common_30 is not None
        and common_30 == expected_common_30
        and common_X == [ridx]
    )

    # Conjunto 2: X + orbita(P) = X + {P,Q,R}
    name_orb = "sigma_%+d_X_mas_orbita_P" % sigma
    labels_orb = labels_X + ["P", "Q", "R"]
    pts_orb = X + [P, Q, R]
    rec_orb, inv_orb = build_set_record(name_orb, pts_orb, labels_orb)

    # Histograma de grados solo de X (informativo)
    X_adj = build_graph(X)
    X_deg_hist = Counter(len(a) for a in X_adj)

    # Control negativo: mutar w sumando 1 a su coordenada x escalada
    w_bad = (w[0] + 1, w[1], w[2], w[3])
    P_w_bad = is_contact(P, w_bad)
    Q_w_bad = is_contact(Q, w_bad)
    r_bad = psub(padd(P, Q), w_bad)
    r_bad_idx = x_index.get(r_bad)
    r_bad_in_X = r_bad_idx is not None
    r_bad_P = is_contact(r_bad, P)
    r_bad_Q = is_contact(r_bad, Q)
    bad_would_pass = bool(
        P_w_bad and Q_w_bad and r_bad_in_X and r_bad_P and r_bad_Q
    )
    control_ok = not bad_would_pass

    checks = {
        "X_27_unicos": bool(len(X) == 27 and x_unique),
        "centroide_esperado": bool(centroid_ok),
        "X_invariante_giro_120": bool(rot_ok),
        "P_Q_w_distintos_y_fuera_de_X": bool(
            PQw_distinct and PQw_disjoint_X
        ),
        "P_contacta_con_X": bool(len(PX) > 0),
        "Q_contacta_con_X": bool(len(QX) > 0),
        "w_contacta_con_X": bool(len(wX) > 0),
        "P_contacta_con_w": bool(P_w),
        "Q_contacta_con_w": bool(Q_w),
        "r_P_mas_Q_menos_w_en_X": bool(r_in_X),
        "r_contacta_con_P_y_Q": bool(r_contact_P and r_contact_Q),
        "r_es_el_otro_vecino_comun": bool(other_common_ok),
        "orbita_tres_puntos_cierra": bool(
            orbit_distinct and orbit_closed and orbit_has_P and orbit_has_Q
        ),
        "orbita_fuera_de_X": bool(orbit_disjoint_X),
        "PQw_30_puntos_unicos": bool(
            len(pts_pqw) == 30 and rec_pqw["puntos_unicos"]
        ),
        "orbita_30_puntos_unicos": bool(
            len(pts_orb) == 30 and rec_orb["puntos_unicos"]
        ),
        "control_negativo_w_rechazado": bool(control_ok),
    }

    rep = {
        "sigma": int(sigma),
        "X": {
            "n": 27,
            "indices": "base 0: 9*i+3*j+k, i,j,k en {0,1,2}",
            "unicos": bool(x_unique),
            "etiquetas": labels_X,
            "coordenadas": [pjson(p) for p in X],
            "centroide_calculado": pjson(G_calc) if G_calc is not None else None,
            "centroide_esperado": pjson(G_expected),
            "centroide_coincide": bool(centroid_ok),
            "invariante_bajo_giro_120": bool(rot_ok),
            "histograma_grados_solo_X": {
                str(d): int(X_deg_hist[d]) for d in sorted(X_deg_hist)
            },
        },
        "extras": {
            "P": pjson(P),
            "Q": pjson(Q),
            "w": pjson(w),
            "P_en_X": bool(P_in_X),
            "Q_en_X": bool(Q_in_X),
            "w_en_X": bool(w_in_X),
        },
        "contactos_P_Q_w_con_X_y_entre_si": {
            "P_con_X_indices": [int(i) for i in PX],
            "P_con_X_etiquetas": [x_label(i) for i in PX],
            "Q_con_X_indices": [int(i) for i in QX],
            "Q_con_X_etiquetas": [x_label(i) for i in QX],
            "w_con_X_indices": [int(i) for i in wX],
            "w_con_X_etiquetas": [x_label(i) for i in wX],
            "P_con_Q": bool(P_Q),
            "P_con_w": bool(P_w),
            "Q_con_w": bool(Q_w),
            "r_P_mas_Q_menos_w": {
                "coordenada": pjson(r_pt),
                "en_X": bool(r_in_X),
                "indice_X": int(ridx) if ridx is not None else None,
                "etiqueta_X": x_label(ridx) if ridx is not None else None,
                "contacta_con_P": bool(r_contact_P),
                "contacta_con_Q": bool(r_contact_Q),
            },
            "vecinos_comunes_de_P_y_Q_en_X": [
                int(i) for i in common_X
            ],
            "vecinos_comunes_de_P_y_Q_en_conjunto_30": [
                int(i) for i in common_30
            ],
            "indices_conjunto_30": {
                "0_a_26": "X",
                "27": "P",
                "28": "Q",
                "29": "w",
            },
            "r_es_el_otro_vecino_comun": bool(other_common_ok),
        },
        "orbita_P_120": {
            "formula_giro": "R120(dx,dy)=(-(dx+dy)/2,(3*dx-dy)/2) alrededor de G",
            "puntos": [pjson(p) for p in orbit],
            "tamano": len(orbit_set),
            "cierra_tras_3_giros": bool(orbit_closed),
            "contiene_P": bool(orbit_has_P),
            "contiene_Q": bool(orbit_has_Q),
            "R_otro_punto": pjson(R),
            "R_en_X": bool(R_in_X),
            "contactos_R_con_X_indices": [int(i) for i in RX],
            "contactos_R_con_X_etiquetas": [x_label(i) for i in RX],
            "contactos_entre_P_Q_R": {
                "P_con_Q": bool(P_Q),
                "P_con_R": bool(P_R),
                "Q_con_R": bool(Q_R),
            },
        },
        "control_negativo_w": {
            "mutacion": "w.x <- w.x + 1 (coordenada escalada)",
            "w_mutado": pjson(w_bad),
            "P_contacta_con_w_mutado": bool(P_w_bad),
            "Q_contacta_con_w_mutado": bool(Q_w_bad),
            "r_mutado": pjson(r_bad),
            "r_mutado_en_X": bool(r_bad_in_X),
            "r_mutado_indice_X": (
                int(r_bad_idx) if r_bad_idx is not None else None
            ),
            "r_mutado_contacta_con_P": bool(r_bad_P),
            "r_mutado_contacta_con_Q": bool(r_bad_Q),
            "rechazado_como_esperado": bool(control_ok),
        },
        "checks": checks,
        "ok_sigma": bool(all(checks.values())),
    }

    return (
        rep,
        rec_pqw,
        inv_pqw,
        rec_orb,
        inv_orb,
    )


# ---------------------------------------------------------------------------
# Informe global
# ---------------------------------------------------------------------------


def build_report():
    por_sigma = {}
    set_records = {}
    set_invs = {}
    set_order = []

    for sigma in (1, -1):
        key = "+1" if sigma == 1 else "-1"
        rep, rec_pqw, inv_pqw, rec_orb, inv_orb = analyze_sigma(sigma)
        por_sigma[key] = rep

        for rec, inv in ((rec_pqw, inv_pqw), (rec_orb, inv_orb)):
            name = rec["nombre"]
            set_records[name] = rec
            set_invs[name] = inv
            set_order.append(name)

    pares = []
    for name_a, name_b in combinations(set_order, 2):
        pares.append(
            find_pair_witness(
                name_a,
                set_invs[name_a],
                name_b,
                set_invs[name_b],
            )
        )

    todos_distinguidos = bool(
        len(pares) == 6 and all(p["distinguidos"] for p in pares)
    )

    sigmas_ok = all(
        por_sigma[k]["ok_sigma"] for k in ("+1", "-1")
    )
    conjuntos_30_ok = all(
        set_records[n]["n_puntos"] == 30 and set_records[n]["puntos_unicos"]
        for n in set_order
    )
    controles_rechazados = all(
        por_sigma[k]["control_negativo_w"]["rechazado_como_esperado"]
        for k in ("+1", "-1")
    )

    checks_globales = {
        "todos_los_sigmas_ok": bool(sigmas_ok),
        "cuatro_conjuntos_30_unicos": bool(
            len(set_order) == 4 and conjuntos_30_ok
        ),
        "seis_pares_distinguidos": bool(todos_distinguidos),
        "controles_negativos_w_rechazados": bool(controles_rechazados),
    }

    root = {
        "descripcion": (
            "Verificacion exacta de los cuatro conjuntos de 30 puntos: "
            "X(sigma) unido a {P,Q,w} y X(sigma) unido a la orbita de P "
            "por giros de 120 grados alrededor del centroide de X."
        ),
        "convencion": {
            "s": "sqrt(33)",
            "campo": "a+b*s con a,b enteros",
            "punto": (
                "x=(xa,xb), y=(ya,yb) representan "
                "x=xa+xb*s, y=ya+yb*s"
            ),
            "distancia_cuadrada": (
                "(a+b*s)/1296, donde (a,b) es el numerador exacto "
                "3*dx^2+dy^2 en Z[sqrt(33)]"
            ),
            "contacto": "distancia_cuadrada exactamente 1, numerador (1296,0)",
            "indices_X": "base 0: 9*i+3*j+k, i,j,k en {0,1,2}",
            "indices_30": (
                "0..26 = X; 27=P; 28=Q; 29=w en X+{P,Q,w} "
                "o 29=R en X+orbita(P)"
            ),
            "hist_distancias": (
                "cada entrada [a,b,cuenta] cuenta pares no ordenados cuya "
                "distancia cuadrada exacta es (a+b*sqrt(33))/1296"
            ),
        },
        "por_sigma": por_sigma,
        "conjuntos_30": {
            name: set_records[name] for name in set_order
        },
        "comparacion_invariantes": {
            "invariantes_exactos": [
                "histograma de grados del grafo de contactos a distancia 1",
                "multiset exacto de todas las distancias cuadradas por pares",
                "multiset de perfiles exactos de distancias por vertice",
                "refinamiento WL con aristas etiquetadas por distancia exacta",
            ],
            "pares": pares,
            "todos_distinguidos": bool(todos_distinguidos),
        },
        "controles": {
            "negativo_w": {
                "mutacion": "w.x <- w.x + 1",
                "rechazado_sigma_+1": bool(
                    por_sigma["+1"]["control_negativo_w"][
                        "rechazado_como_esperado"
                    ]
                ),
                "rechazado_sigma_-1": bool(
                    por_sigma["-1"]["control_negativo_w"][
                        "rechazado_como_esperado"
                    ]
                ),
                "todos_rechazados": bool(controles_rechazados),
            }
        },
        "checks_globales": checks_globales,
        "ok_global": bool(all(checks_globales.values())),
    }
    return root


def main():
    try:
        root = build_report()
    except Exception as exc:
        err = {
            "ok_global": False,
            "error": {
                "tipo": type(exc).__name__,
                "mensaje": str(exc),
            },
        }
        print(json.dumps(err, ensure_ascii=True, indent=2))
        return 1

    print(json.dumps(root, ensure_ascii=True, indent=2))
    return 0 if root.get("ok_global") else 1


if __name__ == "__main__":
    sys.exit(main())
