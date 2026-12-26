#!/usr/bin/env python3
"""Verificador exacto e independiente para Erdős #1208 ($F_d(n)$ para $d >= 3$).

Solo usa la biblioteca estándar: fractions, math, itertools y json.
Toda la aritmética de identidades, distancias y proyecciones es exacta con
fractions.Fraction; no se usan flotantes en las comprobaciones.
"""

from fractions import Fraction
import json
import math
from itertools import combinations, product


def req(cond, msg):
    if not cond:
        raise SystemExit("FALLO: " + msg)


# ---------------------------------------------------------------------------
# Utilidades exactas
# ---------------------------------------------------------------------------

def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Fraction(0))


def norm2(a):
    return dot(a, a)


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c * x for x in a)


def dist2(a, b):
    return norm2(sub(a, b))


def neg(a):
    return tuple(-x for x in a)


# ---------------------------------------------------------------------------
# Check A: exponentes y álgebra exacta de la prueba
# ---------------------------------------------------------------------------

def check_A():
    # Comparaciones de exponentes 2/(6d-7) > 1/(3d-3), d=3..100.
    for d in range(3, 101):
        req(Fraction(2, 6 * d - 7) > Fraction(1, 3 * d - 3),
            f"exponente CFGHUZ falla en d={d}")
    req(Fraction(2, 11) > Fraction(1, 6), "2/11 > 1/6")
    req(Fraction(13, 66) > Fraction(2, 11), "13/66 > 2/11")
    req(Fraction(3, 22) < Fraction(2, 11), "3/22 < 2/11")

    # Identidades de exponentes en la suma diádica y el borrado probabilístico.
    req(Fraction(10, 3) + Fraction(4, 33) == Fraction(38, 11),
        "10/3 + 4/33 = 38/11")

    # p n1: (4 C1)^(-1/3) n1^(2/11 - 4/9 eps')
    pn_n = Fraction(-9, 11) + 1
    pn_e = Fraction(-4, 9)
    req(pn_n == Fraction(2, 11), "exponente n1 de p n1")
    req(pn_e == Fraction(-4, 9), "exponente eps' de p n1")

    # p^4 |Q4|: n1^(-36/11+38/11) eps'^(-16/9+4/3)
    p4q_n = 4 * Fraction(-9, 11) + Fraction(38, 11)
    p4q_e = Fraction(-16, 9) + Fraction(4, 3)
    req(p4q_n == Fraction(2, 11), "cancelación n1 en p^4 |Q4|")
    req(p4q_e == Fraction(-4, 9), "cancelación eps' en p^4 |Q4|")
    req(p4q_n == pn_n and p4q_e == pn_e,
        "p^4 |Q4| y p n1 cancelan exactamente")
    req(p4q_e == Fraction(-16, 9) + Fraction(4, 3),
        "identidad -16/9 + 4/3 = -4/9")
    # Cociente de coeficientes: (4 C1)^(-4/3) C1 / (4 C1)^(-1/3)
    # = (4 C1)^(-1) <= 1/4 para C1 >= 1.
    for C1 in [Fraction(1), Fraction(3, 2), Fraction(10)]:
        req(Fraction(1, 1) / (4 * C1) <= Fraction(1, 4),
            "cociente p^4 |Q4| / (p n1) <= 1/4")

    # p^3 |T|: |T| <= n1^(57/22), p^3 n1^(-27/11) => n1^(3/22)
    p3t_n = Fraction(57, 22) + 3 * Fraction(-9, 11)
    req(p3t_n == Fraction(3, 22), "exponente n1 de p^3 |T|")
    margin = p3t_n - pn_n
    req(margin == Fraction(-1, 22), "margen -1/22 en p^3 |T|")
    p3t_e = 3 * Fraction(-4, 9)
    req(p3t_e - pn_e == Fraction(-8, 9),
        "margen eps' -8/9 en p^3 |T|")

    # Serie geométrica: sum_{j=0}^K 4^{-j} < 4/3 para K=0..30.
    total = Fraction(0)
    for j in range(31):
        total += Fraction(1, 4 ** j)
        req(total < Fraction(4, 3), f"cola diádica falla en K={j}")

    # Umbral T_* >= 2 C0 n1 ell.
    # T_*/(2 C0 n1 ell) >= n1^(1/11) / (2^(5/3) C0);
    # con n1 >= (4 C0)^11 el cociente es >= 2^(1/3) > 1.
    req(Fraction(1, 3) - Fraction(8, 33) == Fraction(1, 11),
        "exponente 1/11 del umbral T_*")
    req(4 ** 3 > 2 ** 5, "4 > 2^(5/3)")
    C0 = Fraction(1)
    # Muestra exacta con eps'=0, n1=4^33 y ell=4^12 (<= 2 n1^(4/11)).
    n1 = 4 ** 33
    ell = 4 ** 12
    req(n1 >= (4 * C0) ** 11, "n1 >= (4 C0)^11 en muestra")
    # n1^(4/11) = (4^33)^(4/11) = 4^12, ell^(1/3)=4^4,
    # n1^(4/3)=4^44, luego T_*=4^48.
    n1_4_11 = 4 ** 12
    n1_4_3 = 4 ** 44
    req(ell <= 2 * n1_4_11, "ell <= 2 n1^(4/11) en muestra")
    req(ell == 4 ** 12 and ell ** 3 == 4 ** 36, "ell perfecto cubo")
    Tstar = n1_4_3 * 4 ** 4
    req(Tstar == 4 ** 48, "T_* exacto en muestra")
    req(Tstar >= 2 * C0 * n1 * ell, "T_* >= 2 C0 n1 ell")

    return {
        "d_range_checked": "3..100",
        "series_K_max": 30,
        "Tstar_sample_ratio_ge_2": True,
        "identities": "all_exact",
    }


# ---------------------------------------------------------------------------
# Check B: proyección estereográfica pi_N : S^3 \ {N} -> R^3
# ---------------------------------------------------------------------------

def pi_N(x):
    den = 1 - x[3]
    req(den != 0, "pi_N sobre el polo N")
    return tuple(x[i] / den for i in range(3))


def pi_N_inv(u):
    nun = norm2(u)
    den = nun + 1
    return (
        Fraction(2) * u[0] / den,
        Fraction(2) * u[1] / den,
        Fraction(2) * u[2] / den,
        (nun - 1) / den,
    )


def sphere_center_radius2(p, alpha):
    """Centro y radio^2 de la imagen estereográfica de <x,p>=alpha."""
    den = p[3] - alpha
    req(den != 0, "denominador p4-alpha nulo")
    c = tuple(-p[i] / den for i in range(3))
    R2 = (1 - alpha * alpha) / (den * den)
    return c, R2


def sphere_alpha_from_r2(r2):
    return Fraction(1) - r2 / 2


def check_B():
    one = Fraction(1)
    # P1 explícito en S^3 cap Q^4, todo en el ortante positivo con p4=0.
    # Procede de cuádruplas pitagóricas exactas (1,2,2,0)/3 y (2,3,6,0)/7.
    raw = [
        (1, 2, 2, 0, 3),
        (2, 1, 2, 0, 3),
        (2, 2, 1, 0, 3),
        (2, 3, 6, 0, 7),
        (2, 6, 3, 0, 7),
        (3, 2, 6, 0, 7),
    ]
    P1 = [tuple(Fraction(a, row[4]) for a in row[:4]) for row in raw]
    N = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))
    n1 = len(P1)

    # Unicidad, unidad, ausencia de antípodas, N fuera de P1.
    req(len(set(P1)) == n1, "P1 con puntos duplicados")
    for p in P1:
        req(norm2(p) == 1, "punto de P1 fuera de S^3")
        req(p != N, "N pertenece a P1")
    for p in P1:
        for q in P1:
            req(q != neg(p), "P1 contiene una pareja antípoda")

    # Delta(P1): distancias al cuadrado positivas determinadas por P1.
    r2_set = set()
    m_r2 = {}
    for i in range(n1):
        for j in range(i + 1, n1):
            r2 = dist2(P1[i], P1[j])
            req(r2 > 0, "distancia nula entre puntos distintos")
            r2_set.add(r2)
            m_r2[r2] = m_r2.get(r2, 0) + 1
    Delta = sorted(r2_set)
    req(len(Delta) >= 1, "Delta(P1) vacío")

    # r^2 < 4 y alpha_r = 1-r^2/2 en (-1,1); N no está en ninguna esfera.
    for r2 in Delta:
        req(0 < r2 < 4, "r^2 fuera de (0,4)")
        alpha = sphere_alpha_from_r2(r2)
        req(-1 < alpha < 1, "alpha_r fuera de (-1,1)")
        for p in P1:
            req(p[3] != alpha, "N pertenece a una esfera S(p,r)")

    # B1: inversa exacta y verificación de la imagen de cada esfera.
    us_test = [
        (Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(-2, 3), Fraction(3, 4)),
        (Fraction(5, 13), Fraction(12, 13), Fraction(0)),
    ]
    # Añadimos también pi_N(q) para q en P1.
    us_test.extend(pi_N(q) for q in P1)
    b1_inverse_checks = 0
    for u in us_test:
        x = pi_N_inv(u)
        req(norm2(x) == 1, "pi_N^{-1}(u) fuera de S^3")
        req(pi_N(x) == u, "pi_N(pi_N^{-1}(u)) != u")
        b1_inverse_checks += 1

    # Identidad polinomial de la esfera en R^3, exacta para todo p,q,r.
    b1_sphere_tests = 0
    for p in P1:
        for r2 in Delta:
            alpha = sphere_alpha_from_r2(r2)
            c, R2 = sphere_center_radius2(p, alpha)
            req(R2 > 0, "R^2 no positiva")
            for q in P1:
                lhs = (dist2(q, p) == r2)
                rhs = (dist2(pi_N(q), c) == R2)
                req(lhs == rhs,
                    "falla equivalencia esfera S^3 <-> esfera imagen")
                b1_sphere_tests += 1

    # B2: todas las esferas imagen son distintas.
    params = []
    for p in P1:
        for r2 in Delta:
            alpha = sphere_alpha_from_r2(r2)
            c, R2 = sphere_center_radius2(p, alpha)
            params.append((c, R2))
    req(len(params) == n1 * len(Delta), "recuento de esferas imagen")
    req(len(set(params)) == len(params), "esferas imagen repetidas")

    # I(tilde P1, tilde Sigma) = sum_r 2 m_r exactamente.
    incidences = 0
    for q in P1:
        tq = pi_N(q)
        for p in P1:
            for r2 in Delta:
                alpha = sphere_alpha_from_r2(r2)
                c, R2 = sphere_center_radius2(p, alpha)
                if dist2(tq, c) == R2:
                    incidences += 1
    incidence_formula = sum(2 * m_r2[r2] for r2 in Delta)
    req(incidences == incidence_formula,
        "I(tilde P1, tilde Sigma) != sum_r 2 m_r")
    req(incidence_formula == n1 * (n1 - 1),
        "incidencia total distinta de n1(n1-1)")

    # B3 (negativo): pareja antípoda {p,-p} con r1^2+r2^2=4 colisiona.
    p = P1[0]
    qneg = neg(p)
    r1 = Fraction(6, 5)
    r2 = Fraction(8, 5)
    r1sq = r1 * r1
    r2sq = r2 * r2
    req(r1sq + r2sq == 4, "r1^2 + r2^2 = 4")
    req(0 < r1 < 2 and 0 < r2 < 2, "radios antípodas en (0,2)")
    alpha1 = sphere_alpha_from_r2(r1sq)
    alpha2 = sphere_alpha_from_r2(r2sq)
    # S(p,r1): <x,p>=alpha1; S(-p,r2): <x,-p>=alpha2 => <x,p>=-alpha2.
    req(alpha1 == -alpha2, "hiperplanos antípodas no coinciden")
    req(qneg == neg(p), "pareja no antípoda")
    req(p[3] - alpha1 != 0 and qneg[3] - alpha2 != 0,
        "N cae en una esfera antípoda del ejemplo")
    c1, R1sq = sphere_center_radius2(p, alpha1)
    c2, R2sq = sphere_center_radius2(qneg, alpha2)
    req(c1 == c2 and R1sq == R2sq,
        "las imágenes de las esferas antípodas no colisionan")
    req(-1 < alpha1 < 1, "esfera antípoda vacía")

    # B4 (negativo): polo N en la esfera, p4=alpha, degenera a plano.
    pb = (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))
    req(norm2(pb) == 1, "polo de ejemplo no unitario")
    alpha_b = pb[3]
    req(alpha_b == Fraction(1, 2), "alpha de ejemplo")
    req(-1 < alpha_b < 1, "alpha de ejemplo fuera de (-1,1)")
    # N está en la esfera S(p_b, r) con r^2 = 2(1-alpha_b) = 1.
    req(sphere_alpha_from_r2(Fraction(1)) == alpha_b,
        "N no pertenece a la esfera degenerada")
    den_b = pb[3] - alpha_b
    req(den_b == 0, "p4-alpha no se anula")
    # Ecuación transformada: (p4-alpha)||u||^2 + 2 p_xyz.u - (p4+alpha)=0.
    # Con p4=alpha=1/2: u1+u2+u3-1=0, un plano (normal no nulo).
    coeffU = den_b
    coeff_u = tuple(2 * pb[i] for i in range(3))
    coeff_c = -(pb[3] + alpha_b)
    req(coeffU == 0, "coeficiente cuadrático no nulo")
    req(any(x != 0 for x in coeff_u), "normal del plano nula")
    req(coeff_u == (one, one, one) and coeff_c == -one,
        "plano degenerado inesperado")
    for u_on in [(one, Fraction(0), Fraction(0)),
                 (Fraction(0), one, Fraction(0)),
                 (Fraction(0), Fraction(0), one),
                 (Fraction(1, 2), Fraction(1, 2), Fraction(0))]:
        x = pi_N_inv(u_on)
        req(dot(x, pb) == alpha_b, "punto del plano no pertenece a la esfera")
    x_off = pi_N_inv((Fraction(0), Fraction(0), Fraction(0)))
    req(dot(x_off, pb) != alpha_b, "punto fuera del plano pertenece a la esfera")

    # B5: eje C^\perp = W^\perp cap S^3.
    # W = span(e1,e2), C = S^3 cap W (circunferencia unidad).
    C_pts = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(3, 5), Fraction(4, 5), Fraction(0), Fraction(0)),
        (Fraction(5, 13), Fraction(12, 13), Fraction(0), Fraction(0)),
    ]
    Wperp_unit = [
        (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(0), Fraction(3, 5), Fraction(4, 5)),
        (Fraction(0), Fraction(0), Fraction(-3, 5), Fraction(4, 5)),
    ]
    for c in C_pts:
        req(norm2(c) == 1, "punto de C no unitario")
        req(c[2] == 0 and c[3] == 0, "punto de C fuera de W")
    positive_counts = 0
    for p_wp in Wperp_unit:
        req(norm2(p_wp) == 1, "p de W^\u22a5 no unitario")
        req(p_wp[0] == 0 and p_wp[1] == 0, "p no está en W^\u22a5")
        for c in C_pts:
            # Certificado algebraico de equidistancia: <p,c>=0 y
            # ||p-c||^2 = ||p||^2 + ||c||^2 = 2.
            req(dot(p_wp, c) == 0, "p de W^\u22a5 no ortogonal a C")
            req(dist2(p_wp, c) == norm2(p_wp) + norm2(c) == 2,
                "distancia a C no constante e igual a 2")
        ds = [dist2(p_wp, c) for c in C_pts]
        req(len(set(ds)) == 1, "p de W^\u22a5 no equidista de C")
        positive_counts += 1
    # El mismo certificado cubre todo p=(0,0,a,b) con a^2+b^2=1:
    # c=(c1,c2,0,0) en C da <p,c>=0 y ||p-c||^2=2.
    req(all(c[2] == 0 and c[3] == 0 for c in C_pts)
        and all(p_wp[0] == 0 and p_wp[1] == 0 for p_wp in Wperp_unit),
        "certificado universal de ortogonalidad W-W^\u22a5")

    # Control negativo: p en S^3 \ W^\perp no equidista de C.
    p_out = (Fraction(3, 5), Fraction(0), Fraction(4, 5), Fraction(0))
    req(norm2(p_out) == 1, "p_out no unitario")
    req(not (p_out[0] == 0 and p_out[1] == 0), "p_out pertenece a W^\u22a5")
    ds_out = set(dist2(p_out, c) for c in C_pts)
    req(len(ds_out) > 1, "p_out equidista de C pese a no estar en W^\u22a5")

    return {
        "n1": n1,
        "delta_size": len(Delta),
        "b1_inverse_checks": b1_inverse_checks,
        "b1_sphere_equivalence_checks": b1_sphere_tests,
        "b2_distinct_image_spheres": len(params),
        "b2_incidences": incidences,
        "b2_incidence_formula": incidence_formula,
        "b3_antipodal_collision_radius2_sum": str(r1sq + r2sq),
        "b4_pole_degenerates_to_plane": True,
        "b5_axis_positive_points": positive_counts,
        "b5_negative_distinct_distances": len(ds_out),
    }


# ---------------------------------------------------------------------------
# Check C: isomorfismo de Freiman de orden 2 R -> Z
# ---------------------------------------------------------------------------

def vec_sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def vec_neg(a):
    return tuple(-x for x in a)


def vec_abs_equal(d, e):
    # |d1 + d2 sqrt2 + d3 sqrt3| = |e1 + e2 sqrt2 + e3 sqrt3|
    # por independencia Q-lineal de 1, sqrt2, sqrt3: d = +/- e.
    return d == e or d == vec_neg(e)


def phi_base(vec, B):
    return sum(vec[j] * (B ** j) for j in range(len(vec)))


def check_C():
    # C1: base B=4M+1 sobre vectores exactos en Q^3 para {1,sqrt2,sqrt3}.
    points = [
        (0, 0, 0),
        (1, 0, 0),
        (0, 1, 0),
        (0, 0, 1),
        (1, 1, 0),
        (1, -1, 1),
        (-1, 2, 0),
        (2, 1, -1),
    ]
    M = max(abs(x) for p in points for x in p)
    B = 4 * M + 1
    req(M == 2 and B == 9, "M y B del ejemplo C1")
    phis = [phi_base(p, B) for p in points]
    req(len(set(phis)) == len(points), "phi no es inyectiva con B=4M+1")
    quadruples = 0
    equalities = 0
    for a, b, c, d in product(range(len(points)), repeat=4):
        quadruples += 1
        dv1 = vec_sub(points[a], points[b])
        dv2 = vec_sub(points[c], points[d])
        exact_eq = vec_abs_equal(dv1, dv2)
        phi_eq = abs(phis[a] - phis[b]) == abs(phis[c] - phis[d])
        req(exact_eq == phi_eq, "phi no preserva exactamente |a-b|=|c-d|")
        if exact_eq:
            equalities += 1

    # C2: base insuficiente B=2M produce una colisión falsa.
    pts2 = [
        (0, 1, 0),   # p
        (0, 0, 0),   # q
        (1, 0, 0),   # r
        (-1, 0, 0),  # s
    ]
    M2 = max(abs(x) for p in pts2 for x in p)
    B2 = 2 * M2
    req(M2 == 1 and B2 == 2, "M2 y B2 del ejemplo C2")
    phis2 = [phi_base(p, B2) for p in pts2]
    # |phi(p)-phi(q)| = |phi(r)-phi(s)| = 2.
    req(abs(phis2[0] - phis2[1]) == 2, "colisión C2 primer par")
    req(abs(phis2[2] - phis2[3]) == 2, "colisión C2 segundo par")
    dv_pq = vec_sub(pts2[0], pts2[1])
    dv_rs = vec_sub(pts2[2], pts2[3])
    req(not vec_abs_equal(dv_pq, dv_rs),
        "en R no debe haber igualdad en el ejemplo C2")

    return {
        "C1_M": M,
        "C1_B": B,
        "C1_points": len(points),
        "C1_quadruples_checked": quadruples,
        "C1_true_equalities": equalities,
        "C1_injective": True,
        "C2_M": M2,
        "C2_B": B2,
        "C2_false_collision_phi_diffs": [2, 2],
        "C2_real_diffs_symbolic": [dv_pq, dv_rs],
    }


# ---------------------------------------------------------------------------
# Check D: Lema 3.3 (g_2(m,t) <= 6 m t^3)
# ---------------------------------------------------------------------------

def round_robin_coloring(n, m_good):
    """1-factorización de K_n (n par), agrupando m factores por color."""
    req(n % 2 == 0, "round_robin requiere n par")
    inf = n - 1
    mod = n - 1
    color = [[None] * n for _ in range(n)]
    factors = n - 1
    for f in range(factors):
        c = f // m_good
        # arista {inf, f}
        color[inf][f] = c
        color[f][inf] = c
        for i in range(1, n // 2):
            a = (f - i) % mod
            b = (f + i) % mod
            req(color[a][b] is None, "arista duplicada en factorización")
            color[a][b] = c
            color[b][a] = c
    for i in range(n):
        for j in range(i + 1, n):
            req(color[i][j] is not None, "arista sin color")
    return color


def analyze_coloring(color, m_good):
    n = len(color)
    max_color = max(
        c for row in color for c in row if c is not None) + 1
    deg = [[0] * max_color for _ in range(n)]
    e_c = [0] * max_color
    for i in range(n):
        for j in range(i + 1, n):
            c = color[i][j]
            deg[i][c] += 1
            deg[j][c] += 1
            e_c[c] += 1
    max_deg = max(max(row) for row in deg)

    # Violación de m-goodness (si existe).
    m_good_violated = max_deg > m_good

    # |C3|: subconjuntos de 3 vértices con al menos dos aristas del mismo color.
    C3 = 0
    for a, b, c in combinations(range(n), 3):
        cols = (color[a][b], color[a][c], color[b][c])
        if len(set(cols)) < 3:
            C3 += 1

    # |C4|: pares no ordenados de aristas disjuntas del mismo color.
    # Para cada color: binom(e_c,2) - sum_v binom(deg[v][c],2).
    C4 = 0
    for c in range(max_color):
        pairs_same_color = math.comb(e_c[c], 2)
        adjacent_pairs = sum(math.comb(deg[v][c], 2) for v in range(n))
        C4 += pairs_same_color - adjacent_pairs

    return {
        "n": n,
        "max_monochromatic_degree": max_deg,
        "violates_m_good": m_good_violated,
        "C3": C3,
        "C4": C4,
    }


def check_D():
    # D1: varios K_n m-good explícitos con n >= 6 m t^3.
    cases_spec = [
        (1, 1, 6),
        (2, 1, 12),
        (3, 1, 18),
        (1, 2, 48),
        (4, 1, 30),
    ]
    d1_records = []
    for m_good, t, n in cases_spec:
        req(n >= 6 * m_good * (t ** 3),
            f"n<6mt^3 en caso D1 {(m_good, t, n)}")
        color = round_robin_coloring(n, m_good)
        stats = analyze_coloring(color, m_good)
        req(not stats["violates_m_good"],
            f"coloración D1 no es m-good: {(m_good, t, n)}")
        C3 = stats["C3"]
        C4 = stats["C4"]
        req(Fraction(C3) <= Fraction(1, 2) * m_good * n * n,
            "cota |C3| <= (1/2) m n^2 falla en D1")
        req(Fraction(C4) <= Fraction(1, 8) * m_good * n ** 3,
            "cota |C4| <= (1/8) m n^3 falla en D1")
        esperanza = (Fraction(2 * t)
                     - Fraction(4 * m_good * t ** 3, n)
                     - Fraction(2 * m_good * t ** 4, n))
        req(esperanza >= Fraction(t),
            "cota de esperanza falla en D1")
        # Igualdad equivalente sin división: 4mt^3+2mt^4 <= tn.
        req(4 * m_good * t ** 3 + 2 * m_good * t ** 4 <= t * n,
            "4mt^3 + 2mt^4 <= tn falla en D1")
        d1_records.append({
            "m": m_good, "t": t, "n": n,
            "C3": C3, "C4": C4,
            "expectation": str(esperanza),
            "bound_C3": str(Fraction(1, 2) * m_good * n * n),
            "bound_C4": str(Fraction(1, 8) * m_good * n ** 3),
        })

    # D2 (negativo): K_6 todo de un color; m=1 se viola y |C3| excede cota.
    n = 6
    m_good = 1
    color_bad = [[0 if i != j else None for j in range(n)] for i in range(n)]
    stats_bad = analyze_coloring(color_bad, m_good)
    req(stats_bad["violates_m_good"], "D2 no viola m-goodness")
    req(stats_bad["max_monochromatic_degree"] > m_good,
        "D2 no tiene vértice con grado monocromático > m")
    req(Fraction(stats_bad["C3"]) > Fraction(1, 2) * m_good * n * n,
        "D2 no excede la cota de C3")
    req(stats_bad["C3"] == 20 and stats_bad["max_monochromatic_degree"] == 5,
        "recuento D2 inesperado")

    return {
        "D1_cases": d1_records,
        "D2": {
            "m": m_good, "n": n,
            "max_monochromatic_degree": stats_bad["max_monochromatic_degree"],
            "C3": stats_bad["C3"],
            "bound_C3": str(Fraction(1, 2) * m_good * n * n),
            "violates_m_good": True,
            "exceeds_bound": True,
        },
    }


def main():
    summary = {
        "status": "ok",
        "A": check_A(),
        "B": check_B(),
        "C": check_C(),
        "D": check_D(),
    }
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
