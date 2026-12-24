#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Independent exact verifier for Erdős #329 Theorem 2 (7/10 parabolic ceiling)."""
from __future__ import annotations

import hashlib
import json
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path


SEVEN_TENTHS = F(7, 10)
BETA_CAP = F(50, 49)
R_CAP = F(43, 50)
LAM_FLOOR = F(49, 50)
GAP_CAP = F(46, 1000)


def fd(x: F) -> str:
    """Representacion exacta legible de un Fraction."""
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)


def poly_mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_add(a, b, sign=1):
    n = max(len(a), len(b))
    out = [F(0)] * n
    for i in range(n):
        if i < len(a):
            out[i] += a[i]
        if i < len(b):
            out[i] += sign * b[i]
    return out


def poly_scale(a, c):
    return [c * x for x in a]


def g2(r: F) -> F:
    """Cuadrado exacto de (2+r)/(3 sqrt(1+r))."""
    return (2 + r) ** 2 / (9 * (1 + r))


def frac_json(x: F):
    return {"num": x.numerator, "den": x.denominator, "str": fd(x)}


def main():
    failures = []
    checks = []

    def require(cond, name, detail=None):
        ok = bool(cond)
        checks.append({"check": name, "ok": ok, "detalle": detail})
        if not ok:
            failures.append(name)
        return ok

    # ------------------------------------------------------------------
    # 1. Identidades exactas con Fraction: J, densidad y perfiles.
    # ------------------------------------------------------------------
    beta_grid = [
        F(1), F(51, 50), BETA_CAP, F(11, 10), F(4, 3), F(3, 2),
        F(7, 5), F(2), F(5, 2), F(3) - F(1, 1000), F(3),
    ]
    r_grid = [F(0), F(1, 4), F(1, 2), F(2, 3), R_CAP, F(22, 25), F(9, 10), F(1)]

    j_rows = []
    j_ident_ok = True
    j_order_ok = True
    for b in beta_grid:
        J = (3 - b) ** 2 / 4
        ident = (J == 1 - (b - 1) + (b - 1) ** 2 / 4)
        diff = J - (2 - b)
        diff_ok = (diff == (b - 1) ** 2 / 4 and diff >= 0)
        bounds_ok = (0 <= J <= 1) if F(1) <= b <= F(3) else True
        j_ident_ok &= ident
        j_order_ok &= diff_ok and bounds_ok
        j_rows.append({
            "beta": fd(b), "J": fd(J), "J_menos_2_menos_beta": fd(diff),
        })
    require(j_ident_ok, "J_identidad_exacta")
    require(j_order_ok, "J_mayor_igual_2_menos_beta_y_en_0_1")

    # Identidad polinomica 64*b - (3+6b-b^2)^2 = (b-1)^3*(9-b).
    # Coeficientes en potencias crecientes de b.
    num_poly = [F(3), F(6), F(-1)]
    lhs_poly = poly_add([F(0), F(64)], poly_mul(num_poly, num_poly), sign=-1)
    poly_b_minus_1_sq = [F(1), F(-2), F(1)]
    poly_b_minus_1_cube = poly_mul(poly_b_minus_1_sq, [F(-1), F(1)])
    rhs_poly = poly_mul(poly_b_minus_1_cube, [F(9), F(-1)])
    poly_factor_ok = (lhs_poly == rhs_poly)
    require(poly_factor_ok, "factorizacion_64b_menos_cuadrado",
            {"lhs": [fd(x) for x in lhs_poly], "rhs": [fd(x) for x in rhs_poly]})

    # Derivada de (3+6b-b^2)/(12 sqrt(b)): el numerador de f' es
    # -3(b-1)^2 / (24 b^(3/2)) = -(b-1)^2/(8 b^(3/2)).
    # Comprobacion polinomica: (6-2b)*2b - (3+6b-b^2) + 3(b-1)^2 = 0.
    deriv_num = poly_add(
        poly_mul([F(6), F(-2)], [F(0), F(2)]),
        num_poly,
        sign=-1,
    )
    deriv_num = poly_add(deriv_num, poly_scale(poly_b_minus_1_sq, F(3)), sign=1)
    diff_deriv_ok = all(c == 0 for c in deriv_num)
    require(diff_deriv_ok, "derivada_perfil_r0_negativa_cuadratica")

    # Densidad w(t) en [0,beta/2] y masa del complemento central.
    density_ok = True
    density_rows = []
    for b in beta_grid:
        if F(1) <= b <= F(2):
            a = b - 1
            area_half = (a - a * a / 2) + (2 - b) * (b / 2 - a)
        elif F(2) <= b <= F(3):
            area_half = F(1, 2)
        else:
            density_ok = False
            area_half = F(-1)
        total = 2 * area_half
        a_center = (b - 1) / 2
        comp = 2 * (a_center - a_center * a_center / 2)
        rem = 1 - comp
        J = (3 - b) ** 2 / 4
        ok = (total == 1 and rem == J and comp == (b - 1) - (b - 1) ** 2 / 4)
        density_ok &= ok
        density_rows.append({
            "beta": fd(b), "masa_total": fd(total), "masa_complemento": fd(comp),
            "masa_restante": fd(rem), "J": fd(J),
        })
    require(density_ok, "densidad_w_masa_total_1_y_restante_J")
    require(F(1) <= BETA_CAP <= F(3), "beta_cap_en_rango_1_3")

    # Cota en r: 9 N(b,r)^2 <= b (2+r)^2, N=1-(1-r)(3-b)^2/12.
    interp_ok = True
    for b in beta_grid:
        for r in r_grid:
            if not (F(1) <= b <= F(3) and F(0) <= r <= F(1)):
                continue
            N = 1 - (1 - r) * (3 - b) ** 2 / 12
            if N < 0 or 9 * N * N > b * (2 + r) ** 2:
                interp_ok = False
    require(interp_ok, "cota_2_mas_r_sobre_3_por_interpolacion_exacta")

    # g(r)=(2+r)/(3 sqrt(1+r)); g(43/50)<7/10.
    g2_cap = g2(R_CAP)
    g2_seven = SEVEN_TENTHS ** 2
    g2_r44 = g2(F(44, 50))
    require(g2_cap < g2_seven, "g_43_50_estrictamente_menor_que_7_10",
            {"g2": frac_json(g2_cap), "setenta2": frac_json(g2_seven),
             "margen": frac_json(g2_seven - g2_cap)})
    require(g2_r44 > g2_seven, "frontera_44_50_es_mayor_que_7_10_control_negativo",
            {"g2": frac_json(g2_r44), "setenta2": frac_json(g2_seven)})
    require(g2(F(1)) == F(1, 2) and g2(F(1)) > g2_seven, "g_maxima_en_r_1_es_1_raiz2")
    # Monotonia: g'(r)=r/(6(1+r)^(3/2)) >=0.
    g_mon = True
    for r in r_grid:
        # identidad (1/3)(sqrt(1+r)-(2+r)/(2sqrt(1+r)))/(1+r) = r/(6(1+r)^(3/2))
        lhs = (1 + r) - (2 + r) / 2
        if lhs != r / 2:
            g_mon = False
    require(g_mon, "g_derivada_no_negativa_para_r_mayor_igual_0")

    # Lambda > 49/50 para 0<=r<=1: lambda * g(r)^2 <= (49/50)*(1/2)=49/100.
    lambda_cap_product = LAM_FLOOR * F(1, 2)
    require(lambda_cap_product == SEVEN_TENTHS ** 2, "lambda_49_50_igualdad_exacta_con_7_10")
    require(LAM_FLOOR / 20 == F(49, 1000) and F(49, 1000) > GAP_CAP,
            "lambda_sobre_20_supera_49_y_46_milesimas")

    # Beta < 50/49: en r=1, 1/sqrt(2 beta) <= 7/10 para beta>=50/49.
    beta_boundary_sq = F(1) / (2 * BETA_CAP)
    require(beta_boundary_sq == SEVEN_TENTHS ** 2, "beta_50_49_frontera_igual_a_7_10")
    require(F(1) / (2 * F(51, 50)) > SEVEN_TENTHS ** 2,
            "beta_51_50_frontera_adulterada_falla")
    # r=0: H0=(1-J/3)/sqrt(beta)<=2/3; ya probado por factorizacion.
    # Maximo en r in [0,1] en extremos por derivada afil con pendiente J/3>=0.
    max_endpoint_ok = True
    for b in beta_grid:
        if not (F(1) <= b <= F(3)):
            continue
        J = (3 - b) ** 2 / 4
        slope = J / 3
        intercept = J - 1
        # signo de la derivada de H(r)=(1-J/3+rJ/3)/sqrt(1+r):
        # numerador = slope*r + intercept, afin creciente (slope>=0).
        vals = [slope * r + intercept for r in (F(0), F(1))]
        if not (vals[0] <= vals[1] and slope >= 0):
            max_endpoint_ok = False
        # H0^2 <= 4/9 y H1^2=1/(2b)
        if 9 * (1 - J / 3) ** 2 > 4 * b:
            max_endpoint_ok = False
    require(max_endpoint_ok, "H_maximo_en_extremos_y_H0_cota_2_3")

    # Proporcion faltante: lambda-m < lambda - 7/10 sqrt(93 lambda/50)
    # crece en [49/50,1] y en 1 es < 46/1000.
    # Comparacion exacta de cuadrados: 7/10 sqrt(93/50) > 954/1000 = 477/500.
    lhs_sq = (F(7, 10) ** 2) * F(93, 50)
    rhs_sq = F(954, 1000) ** 2
    require(lhs_sq > rhs_sq, "hueco_en_lambda_1_menor_que_46_milesimas",
            {"izq_cuadrado": frac_json(lhs_sq), "der_cuadrado": frac_json(rhs_sq),
             "margen": frac_json(lhs_sq - rhs_sq)})
    # Derivada F'(lambda)=1 - (7/20)*sqrt(93/50)/sqrt(lambda) > 0:
    # cuadrado del termino negativo <= 93/400 < 1 en lambda>=49/50.
    deriv_ratio_max = (F(7, 20) ** 2) * F(93, 50) / LAM_FLOOR
    require(deriv_ratio_max == F(93, 400) and deriv_ratio_max < 1,
            "funcion_hueco_creciente_en_49_50_1")

    # ------------------------------------------------------------------
    # 2. Constantes del acarreo interno y contradiccion.
    # ------------------------------------------------------------------
    u0_max = F(1, 20)
    side = 2 - BETA_CAP - u0_max
    require(side > 0, "lado_area_interna_positivo", {"lado": fd(side)})
    area1_min = side ** 2 / 2
    area2_min = LAM_FLOOR ** 2 / 2
    clash_const = area1_min * area2_min
    low_bound = clash_const / 4  # cada baja cubre como maximo 4 choques
    require(low_bound > GAP_CAP, "acarreo_interno_contradice_cota_46_milesimas",
            {"choques_const": frac_json(clash_const),
             "cota_bajas": frac_json(low_bound),
             "margen_sobre_46_milesimas": frac_json(low_bound - GAP_CAP),
             "cota_bajas_decimal": float(low_bound)})
    require(clash_const / 8 < GAP_CAP,
            "factor_8_adulterado_no_produce_contradiccion_control_negativo")

    # Identidad del area de alturas: lambda^2 - (h0^2+(lambda-h0)^2)/2
    # = lambda^2/2 + h0*(lambda-h0) >= lambda^2/2.
    area2_ok = True
    area2_rows = []
    for lam in (LAM_FLOOR, F(49, 50) + F(1, 100), F(1)):
        for h0 in (F(0), lam / 4, lam / 2, lam, F(1, 20)):
            if not (0 <= h0 <= lam):
                continue
            exact_area = lam ** 2 - (h0 ** 2 + (lam - h0) ** 2) / 2
            simpl = lam ** 2 / 2 + h0 * (lam - h0)
            if exact_area != simpl or exact_area < lam ** 2 / 2:
                area2_ok = False
            area2_rows.append({"lambda": fd(lam), "h0": fd(h0),
                               "area": fd(exact_area)})
    require(area2_ok, "area_alturas_formula_exacta_y_cota")

    # ------------------------------------------------------------------
    # 3. Fuerza bruta entera con p pequenos, B>=p, incluido B>2p.
    # ------------------------------------------------------------------
    primes = [3, 5, 7, 11, 13, 17]
    # Cada Q se da por (A,C,D) antes de reducir modulo p; A nunca es 0 mod p.
    quads = [
        ("x^2", 1, 0, 0),
        ("x^2+x+1", 1, 1, 1),
        ("2x^2+3x+1", 2, 3, 1),
        ("x^2-x+2", 1, -1, 2),
    ]

    def b_list(p):
        return [p, p + 1, 2 * p - 1, 2 * p, 2 * p + 1, 3 * p, 3 * p + 2, 4 * p + 1]

    def brute_force_for_T(q, p, A, C, D, B, T, x0):
        marks = [T + x + B * q[x] for x in range(p)]
        f = marks[x0]
        rhs = [marks[z] + f for z in range(p)]
        full = []
        for x in range(p):
            mx = marks[x]
            for y in range(p):
                s = mx + marks[y]
                for z in range(p):
                    if s == rhs[z]:
                        full.append((x, y, z))
        return marks, full

    bf = {
        "primes": primes,
        "cuadraticas": [q[0] for q in quads],
        "B_por_primo": {str(p): b_list(p) for p in primes},
        "configs": 0,
        "x0_cases": 0,
        "full_total": 0,
        "full_trivial": 0,
        "full_nontrivial": 0,
        "internal_total": 0,
        "internal_e_nonzero": 0,
        "internal_e_zero": 0,
        "e_zero_x0_cases": 0,
        "e_zero_internal_cases": 0,
        "e_zero_modular_pairs_total": 0,
        "modular_pairs_total": 0,
        "modular_wrapped_total": 0,
        "modular_inrange_false_total": 0,
        "inrange_false_multipliers": {},
        "B_gt_2p_configs": 0,
        "B_gt_2p_x0_cases": 0,
        "B_gt_2p_internal_total": 0,
        "B_gt_2p_modular_pairs": 0,
        "B_gt_2p_full_nontrivial": 0,
        "B_multiple_p_configs": 0,
        "B_multiple_p_e_zero_cases": 0,
        "B_nonmultiple_p_e_zero_cases": 0,
        "max_pos_x_e_nonzero": 0,
        "max_pos_y_e_nonzero": 0,
        "max_pos_z_e_nonzero": 0,
        "max_distinct_incidence_e_nonzero": 0,
        "max_role_incidence_e_nonzero": 0,
        "fixed_result_two_roots_observed": 0,
        "double_root_result_observed": 0,
        "diagonal_summands_observed": 0,
        "internal_trivial_equalities": 0,
        "pole_violations_e_nonzero": 0,
        "e_zero_pole_violations": 0,
        "e_formula_mismatches": 0,
        "internal_vs_full_mismatches": 0,
        "e_nonzero_internal_modular_violations": 0,
        "positive_example_max4": None,
        "positive_example_posz2": None,
        "positive_example_e0_modular_gt4": None,
        "per_prime": {},
        "T_invariance_tests": 0,
    }

    per_prime = {}
    bf_ok = True

    for p in primes:
        pp = {
            "configs": 0, "x0_cases": 0, "full_total": 0, "full_nontrivial": 0,
            "internal_e_nonzero": 0, "internal_e_zero": 0,
            "modular_pairs": 0, "wrapped": 0,
            "B_gt_2p_x0_cases": 0, "B_gt_2p_internal": 0,
            "e_zero_cases": 0,
        }
        for qname, A0, C0, D0 in quads:
            A, C, D = A0 % p, C0 % p, D0 % p
            if A % p == 0:
                bf_ok = False
                continue
            q = [(A * x * x + C * x + D) % p for x in range(p)]
            inv2A = pow((2 * A) % p, -1, p)
            for B in b_list(p):
                bf["configs"] += 1
                pp["configs"] += 1
                if B > 2 * p:
                    bf["B_gt_2p_configs"] += 1
                if B % p == 0:
                    bf["B_multiple_p_configs"] += 1
                T = 0
                for x0 in range(p):
                    bf["x0_cases"] += 1
                    pp["x0_cases"] += 1
                    if B > 2 * p:
                        bf["B_gt_2p_x0_cases"] += 1
                        pp["B_gt_2p_x0_cases"] += 1
                    marks, full = brute_force_for_T(q, p, A, C, D, B, T, x0)
                    f = marks[x0]
                    c = x0 + B
                    q0 = q[x0]
                    d = q0 - 1
                    c_mod = c % p

                    Qc = (A * c_mod * c_mod + C * c_mod + D) % p
                    e = ((Qc - d) * inv2A) % p
                    num_expected = (2 * A * B * x0 + A * B * B + C * B + 1) % p
                    e_from_num = (num_expected * inv2A) % p
                    if e != e_from_num:
                        bf["e_formula_mismatches"] += 1
                        bf_ok = False

                    if e == 0:
                        bf["e_zero_x0_cases"] += 1
                        pp["e_zero_cases"] += 1
                        if B % p == 0:
                            bf["B_multiple_p_e_zero_cases"] += 1
                        else:
                            bf["B_nonmultiple_p_e_zero_cases"] += 1
                        if B % p == 0:
                            bf_ok = False  # si p|B, el numerador es 1: no puede ser 0

                    # Fuerza bruta entera: total, triviales y no triviales.
                    full_set = set(full)
                    full_triv = [tr for tr in full if sorted((tr[0], tr[1])) == sorted((tr[2], x0))]
                    full_triv_count = len(full_triv)
                    bf["full_total"] += len(full)
                    pp["full_total"] += len(full)
                    bf["full_trivial"] += full_triv_count
                    full_nontriv = len(full) - full_triv_count
                    bf["full_nontrivial"] += full_nontriv
                    pp["full_nontrivial"] += full_nontriv
                    if B > 2 * p:
                        bf["B_gt_2p_full_nontrivial"] += full_nontriv
                    if full_triv_count != 2 * p - 1:
                        bf_ok = False

                    # Choques internos exactos: ecuacion entera + acarreo x+y-z=c.
                    internal_from_full = {
                        (x, y, z) for (x, y, z) in full
                        if x + y - z == c and q[x] + q[y] == q[z] + d
                    }
                    internal_pairs = set()
                    for x in range(p):
                        for y in range(p):
                            z = x + y - c
                            if 0 <= z < p and q[x] + q[y] == q[z] + d:
                                if marks[x] + marks[y] != marks[z] + f:
                                    bf["internal_vs_full_mismatches"] += 1
                                    bf_ok = False
                                internal_pairs.add((x, y, z))
                    if internal_pairs != internal_from_full:
                        bf["internal_vs_full_mismatches"] += 1
                        bf_ok = False
                    internal = sorted(internal_pairs)

                    if B > 2 * p and internal:
                        bf_ok = False
                    bf["internal_total"] += len(internal)
                    if B > 2 * p:
                        bf["B_gt_2p_internal_total"] += len(internal)
                        pp["B_gt_2p_internal"] += len(internal)

                    # Conteo modular (x-c)(y-c)=e y clasificacion de arranques.
                    mod_pairs = []
                    for x in range(p):
                        for y in range(p):
                            if ((x - c) % p) * ((y - c) % p) % p == e:
                                mod_pairs.append((x, y))
                    wrapped = 0
                    inrange_false = 0
                    mod_exact = 0
                    for x, y in mod_pairs:
                        zz = x + y - c
                        zres = zz % p
                        if 0 <= zz < p:
                            if q[x] + q[y] == q[zres] + d:
                                mod_exact += 1
                            else:
                                inrange_false += 1
                                mult = (q[x] + q[y] - q[zres] - d) // p
                                if (q[x] + q[y] - q[zres] - d) % p != 0:
                                    bf_ok = False
                                key = str(mult)
                                bf["inrange_false_multipliers"][key] = (
                                    bf["inrange_false_multipliers"].get(key, 0) + 1
                                )
                        else:
                            wrapped += 1
                    if mod_exact != len(internal):
                        # Si e=0 y B>=p, el conjunto interno exacto debe ser vacio;
                        # los candidatos modulares en rango tambien deben ser falsos.
                        if not (e == 0 and len(internal) == 0):
                            bf_ok = False
                    bf["modular_pairs_total"] += len(mod_pairs)
                    pp["modular_pairs"] += len(mod_pairs)
                    bf["modular_wrapped_total"] += wrapped
                    pp["wrapped"] += wrapped
                    bf["modular_inrange_false_total"] += inrange_false
                    if B > 2 * p:
                        bf["B_gt_2p_modular_pairs"] += len(mod_pairs)

                    if e == 0:
                        bf["internal_e_zero"] += len(internal)
                        pp["internal_e_zero"] += len(internal)
                        bf["e_zero_modular_pairs_total"] += len(mod_pairs)
                        if internal:
                            # B>=p hace imposible el acarreo exacto con x o y = c mod p;
                            # si apareciera, se contabiliza y se falla la separacion.
                            bf_ok = False
                        # Todos los candidatos modulares tienen polo x=c o y=c modulo p.
                        for x, y in mod_pairs:
                            if (x - c) % p != 0 and (y - c) % p != 0:
                                bf["e_zero_pole_violations"] += 1
                                bf_ok = False
                        # Control negativo: el conjunto modular e=0 tiene una baja con >4.
                        mc = Counter()
                        for x, y in mod_pairs:
                            zres = (x + y - c) % p
                            for w in {x, y, zres}:
                                mc[w] += 1
                        if mc:
                            wmax, vmax = max(mc.items(), key=lambda kv: kv[1])
                            if vmax > 4 and bf["positive_example_e0_modular_gt4"] is None:
                                bf["positive_example_e0_modular_gt4"] = {
                                    "p": p, "B": B, "x0": x0, "e": 0,
                                    "indice": wmax, "incidencias_modulares": vmax,
                                    "mod_pairs": len(mod_pairs),
                                }
                    else:
                        bf["internal_e_nonzero"] += len(internal)
                        pp["internal_e_nonzero"] += len(internal)
                        posx = Counter()
                        posy = Counter()
                        posz = Counter()
                        role = Counter()
                        touch = Counter()
                        for x, y, z in internal:
                            posx[x] += 1
                            posy[y] += 1
                            posz[z] += 1
                            role[x] += 1
                            role[y] += 1
                            role[z] += 1
                            for w in {x, y, z}:
                                touch[w] += 1
                            # Polos excluidos y congruencia modular de e.
                            if (x - c) % p == 0 or (y - c) % p == 0:
                                bf["pole_violations_e_nonzero"] += 1
                                bf_ok = False
                            if ((x - c) % p) * ((y - c) % p) % p != e:
                                bf["e_nonzero_internal_modular_violations"] += 1
                                bf_ok = False
                            # Igualdad trivial {x,y}={z,x0}: no debe darse.
                            if sorted((x, y)) == sorted((z, x0)):
                                bf["internal_trivial_equalities"] += 1
                                bf_ok = False
                            if x == y:
                                bf["diagonal_summands_observed"] += 1
                        mx = max(posx.values(), default=0)
                        my = max(posy.values(), default=0)
                        mz = max(posz.values(), default=0)
                        md = max(touch.values(), default=0)
                        mr = max(role.values(), default=0)
                        bf["max_pos_x_e_nonzero"] = max(bf["max_pos_x_e_nonzero"], mx)
                        bf["max_pos_y_e_nonzero"] = max(bf["max_pos_y_e_nonzero"], my)
                        bf["max_pos_z_e_nonzero"] = max(bf["max_pos_z_e_nonzero"], mz)
                        bf["max_distinct_incidence_e_nonzero"] = max(
                            bf["max_distinct_incidence_e_nonzero"], md
                        )
                        bf["max_role_incidence_e_nonzero"] = max(
                            bf["max_role_incidence_e_nonzero"], mr
                        )
                        if mx > 1 or my > 1 or mz > 2 or md > 4 or mr > 4:
                            bf_ok = False
                        bf["fixed_result_two_roots_observed"] += sum(
                            1 for cnt in posz.values() if cnt == 2
                        )
                        if mz == 2 and bf["positive_example_posz2"] is None:
                            for z, cnt in posz.items():
                                if cnt == 2:
                                    bf["positive_example_posz2"] = {
                                        "p": p, "B": B, "x0": x0, "e": e,
                                        "Q": qname, "z": z, "posz": 2,
                                        "pares": [(x, y, zz) for x, y, zz in internal if zz == z],
                                    }
                                    break
                        # Raiz doble de la cuadratica fijado z (discriminante 0).
                        for z, cnt in posz.items():
                            delta = ((z - c) * (z - c) - 4 * e) % p
                            if delta == 0:
                                bf["double_root_result_observed"] += 1
                                if cnt > 1:
                                    bf_ok = False
                        if md >= 4 and bf["positive_example_max4"] is None:
                            for w, cnt in touch.items():
                                if cnt == 4:
                                    bf["positive_example_max4"] = {
                                        "p": p, "B": B, "A": A, "C": C, "D": D,
                                        "Q": qname, "x0": x0, "e": e, "indice": w,
                                        "incidencias_distintas": cnt,
                                        "roles": {
                                            "x": posx.get(w, 0), "y": posy.get(w, 0),
                                            "z": posz.get(w, 0),
                                        },
                                        "choques": [
                                            tr for tr in internal if w in tr
                                        ],
                                    }
                                    break
        per_prime[str(p)] = pp
    bf["per_prime"] = per_prime

    require(bf["e_formula_mismatches"] == 0, "e_igual_a_numerador_lineal_sobre_2A")
    require(bf["internal_vs_full_mismatches"] == 0,
            "choques_internos_coinciden_con_fuerza_bruta_entera")
    require(bf["pole_violations_e_nonzero"] == 0,
            "e_no_nulo_excluye_polos_x_o_y_igual_c")
    require(bf["internal_trivial_equalities"] == 0,
            "ningun_choque_interno_es_igualdad_trivial")
    require(bf["max_pos_x_e_nonzero"] <= 1 and bf["max_pos_y_e_nonzero"] <= 1,
            "fijado_sumando_maximo_1_choque_con_e_no_nulo",
            {"max_x": bf["max_pos_x_e_nonzero"], "max_y": bf["max_pos_y_e_nonzero"]})
    require(bf["max_pos_z_e_nonzero"] <= 2,
            "fijado_resultado_maximo_2_choques_con_e_no_nulo",
            {"max_z": bf["max_pos_z_e_nonzero"]})
    require(bf["max_distinct_incidence_e_nonzero"] <= 4 and
            bf["max_role_incidence_e_nonzero"] <= 4,
            "cada_baja_cubre_como_maximo_4_choques_con_e_no_nulo",
            {"max_distintas": bf["max_distinct_incidence_e_nonzero"],
             "max_roles": bf["max_role_incidence_e_nonzero"]})
    require(bf["positive_example_max4"] is not None,
            "control_positivo_alcanza_4_incidencias_con_e_no_nulo")
    require(bf["positive_example_posz2"] is not None,
            "control_positivo_resultado_con_2_raices")
    require(bf["modular_wrapped_total"] > 0,
            "hay_candidatos_modulares_arrollados_que_no_son_choques_internos")
    require(bf["modular_inrange_false_total"] > 0,
            "hay_candidatos_modulares_en_rango_con_carry_p_falso")
    require(bf["B_gt_2p_x0_cases"] > 0 and bf["B_gt_2p_internal_total"] == 0,
            "B_mayor_2p_no_produce_choques_internos_exactos",
            {"x0_cases": bf["B_gt_2p_x0_cases"],
             "internos": bf["B_gt_2p_internal_total"],
             "modulares": bf["B_gt_2p_modular_pairs"]})
    require(bf["B_gt_2p_modular_pairs"] > 0,
            "B_mayor_2p_engañaria_a_verificador_modular_ingenuo")
    require(bf["B_multiple_p_e_zero_cases"] == 0,
            "si_p_divide_B_entonces_e_nunca_es_cero")
    require(bf["e_zero_x0_cases"] > 0 and bf["e_zero_internal_cases"] == 0,
            "casos_e_cero_separados_sin_choques_internos_exactos",
            {"casos_x0_e_cero": bf["e_zero_x0_cases"],
             "internos_e_cero": bf["e_zero_internal_cases"],
             "modulares_e_cero": bf["e_zero_modular_pairs_total"]})
    require(bf["e_zero_pole_violations"] == 0,
            "en_e_cero_todo_candidato_modular_es_polo_x_o_y_igual_c")
    require(bf["positive_example_e0_modular_gt4"] is not None,
            "control_negativo_e_cero_modular_supera_4_si_se_mezcla",
            bf["positive_example_e0_modular_gt4"])
    # Comprobacion exacta del numero de triviales por caso: 2p-1.
    # Se verifica indirectamente en el bucle; aqui se registra el total esperado.
    expected_trivial_total = 0
    for p in primes:
        expected_trivial_total += (len(quads) * len(b_list(p)) * p) * (2 * p - 1)
    require(bf["full_trivial"] == expected_trivial_total,
            "total_de_igualdades_triviales_brutas_es_2p_menos_1_por_caso",
            {"observado": bf["full_trivial"], "esperado": expected_trivial_total})

    # Invariancia en T (la ecuacion entera cancela T, se comprueba explicitamente).
    t_ok = True
    for p in primes:
        A, C, D = 1 % p, 0, 0
        q = [(A * x * x + C * x + D) % p for x in range(p)]
        for B in (p, p + 1, 2 * p + 1):
            for x0 in (0, p // 2, p - 1):
                _, f0 = brute_force_for_T(q, p, A, C, D, B, 0, x0)
                _, f1 = brute_force_for_T(q, p, A, C, D, B, 17 * p + 5, x0)
                if set(f0) != set(f1):
                    t_ok = False
                bf["T_invariance_tests"] += 1
    require(t_ok, "fuerza_bruta_invariante_en_T")

    require(bf_ok, "sin_fallos_internos_en_fuerza_bruta")

    # ------------------------------------------------------------------
    # 4. Controles negativos (adulteraciones) y positivos.
    # ------------------------------------------------------------------
    def check_J_mutant(candidate_fn):
        for b in beta_grid:
            if not (F(1) <= b <= F(3)):
                continue
            Jtrue = (3 - b) ** 2 / 4
            if candidate_fn(b) != Jtrue:
                return False
        return True

    mut_old_J = check_J_mutant(lambda b: 2 - b)
    mut_J_minus = check_J_mutant(lambda b: (3 - b) ** 2 / 4 - F(1, 1000))
    require(not mut_old_J, "adulteracion_J_viejo_2_menos_beta_rechazada")
    require(not mut_J_minus, "adulteracion_J_restado_1_milesima_rechazada")

    # Frontera r=44/50: la supuesta cota r>44/50 no se deduce porque g(44/50)>7/10.
    require(not (g2(F(44, 50)) < g2_seven),
            "adulteracion_umbral_r_44_50_rechazada")

    # Frontera beta=51/50: 1/sqrt(2 beta) > 7/10, no se deduce beta<51/50.
    require(not (F(1) / (2 * F(51, 50)) <= g2_seven),
            "adulteracion_umbral_beta_51_50_rechazada")

    # Umbral de hueco 52/1000: la cota inferior 51.87/1000 ya no contradice.
    require(not (low_bound > F(52, 1000)),
            "adulteracion_hueco_52_milesimas_rechazada")

    # Factor de incidencia 8: la cota inferior deja de superar 46/1000.
    require(not (clash_const / 8 > GAP_CAP),
            "adulteracion_factor_ocho_incidencias_rechazada")

    # Estricto: en la frontera beta=50/49, r=1, lambda=1 la cota es exactamente 7/10.
    # Con hipotesis estricta R>7/10 hay contradiccion; con hipotesis no estricta R>=7/10
    # el punto frontera R=7/10 sobreviviria.
    boundary_upper_sq = F(1) * F(1) / (2 * BETA_CAP)
    strict_rejects_boundary = boundary_upper_sq <= g2_seven  # contradice R>7/10
    nonstrict_mutant_leaks_boundary = boundary_upper_sq < g2_seven  # falso: no refuta R>=7/10
    require(strict_rejects_boundary, "frontera_estricta_beta_50_49_rechazada")
    require(not nonstrict_mutant_leaks_boundary,
            "adulteracion_desigualdad_no_estricta_en_frontera_rechazada")

    # Adulteracion de max-3 incidencias: el ejemplo positivo con 4 la refuta.
    req4 = bf["positive_example_max4"]
    require(req4 is not None and not (req4["incidencias_distintas"] <= 3),
            "adulteracion_maximo_3_incidencias_rechazada_por_ejemplo")

    # Contaminar e=0 en el conteo max-4: el ejemplo modular e=0 tiene >4.
    e0ex = bf["positive_example_e0_modular_gt4"]
    require(e0ex is not None and not (e0ex["incidencias_modulares"] <= 4),
            "adulteracion_mezclar_e_cero_en_max_4_rechazada")

    # Contaminar B>2p con arranque modular: el interno exacto es 0.
    require(bf["B_gt_2p_internal_total"] == 0 and
            not (bf["B_gt_2p_modular_pairs"] == 0),
            "adulteracion_contar_modulares_como_internos_en_B_mayor_2p_rechazada")

    # ------------------------------------------------------------------
    # 5. Resumen JSON.
    # ------------------------------------------------------------------
    controles_negativos = [
        {"nombre": "J_viejo_2_menos_beta", "rechazado": not mut_old_J},
        {"nombre": "J_restar_1_milesima", "rechazado": not mut_J_minus},
        {"nombre": "umbral_r_44_50", "rechazado": not (g2(F(44, 50)) < g2_seven)},
        {"nombre": "umbral_beta_51_50",
         "rechazado": not (F(1) / (2 * F(51, 50)) <= g2_seven)},
        {"nombre": "hueco_52_milesimas", "rechazado": not (low_bound > F(52, 1000))},
        {"nombre": "factor_ocho_incidencias", "rechazado": not (clash_const / 8 > GAP_CAP)},
        {"nombre": "desigualdad_no_estricta_frontera",
         "rechazado": not nonstrict_mutant_leaks_boundary},
        {"nombre": "maximo_3_incidencias", "rechazado": not (req4["incidencias_distintas"] <= 3)},
        {"nombre": "mezclar_e_cero_modular_en_max_4",
         "rechazado": not (e0ex["incidencias_modulares"] <= 4)},
        {"nombre": "contar_modulares_como_internos_en_B_mayor_2p",
         "rechazado": bf["B_gt_2p_internal_total"] == 0 and bf["B_gt_2p_modular_pairs"] > 0},
    ]
    for c in controles_negativos:
        require(c["rechazado"], "control_negativo_" + c["nombre"])

    exacto = {
        "J": {
            "formula": "(3-beta)^2/4",
            "identidad_densidad": "J = 1-(beta-1)+(beta-1)^2/4 = (3-beta)^2/4",
            "J_menos_2_menos_beta": "(beta-1)^2/4 >= 0",
            "filas": j_rows,
            "densidad": density_rows,
            "factorizacion": {"lhs_poly": [fd(x) for x in lhs_poly],
                              "rhs_poly": [fd(x) for x in rhs_poly]},
        },
        "cotas": {
            "beta_cap": fd(BETA_CAP),
            "r_cap": fd(R_CAP),
            "lambda_floor": fd(LAM_FLOOR),
            "gap_cap": fd(GAP_CAP),
            "g2_43_50": frac_json(g2_cap),
            "g2_7_10": frac_json(g2_seven),
            "g2_44_50_control": frac_json(g2_r44),
            "beta_50_49_cuadrado": frac_json(beta_boundary_sq),
            "hueco_lambda_1_comparacion_cuadrados": {
                "izq": frac_json(lhs_sq), "der": frac_json(rhs_sq),
                "margen": frac_json(lhs_sq - rhs_sq),
            },
            "derivada_funcion_hueco_ratio_max": frac_json(deriv_ratio_max),
        },
        "acarreo_interno": {
            "c": "x0+B",
            "d": "q(x0)-1",
            "j": "1-q(x0)",
            "e": "(Q(c)-d)/(2A) = (2ABx0+AB^2+CB+1)/(2A) mod p",
            "lado_area": fd(side),
            "area1_min": frac_json(area1_min),
            "area2_min": frac_json(area2_min),
            "choques_const": frac_json(clash_const),
            "bajas_const_entre_16": frac_json(low_bound),
            "margen_sobre_46_milesimas": frac_json(low_bound - GAP_CAP),
            "filas_area2": area2_rows,
        },
        "checks_exactos": checks,
    }

    summary = {
        "parte": "A_verificador_ciego",
        "ok": len(failures) == 0,
        "fallos": failures,
        "exacto": exacto,
        "fuerza_bruta": bf,
        "controles": {
            "positivos": {
                "identidades_J_y_densidad": bool(j_ident_ok and j_order_ok and density_ok),
                "cotas_estrictas_y_constantes": bool(low_bound > GAP_CAP),
                "ejemplo_4_incidencias": bf["positive_example_max4"],
                "ejemplo_resultado_2_raices": bf["positive_example_posz2"],
                "ejemplo_e_cero_modular_gt4": bf["positive_example_e0_modular_gt4"],
                "B_mayor_2p_internos_cero": {
                    "x0_cases": bf["B_gt_2p_x0_cases"],
                    "internos_exactos": bf["B_gt_2p_internal_total"],
                    "modulares": bf["B_gt_2p_modular_pairs"],
                },
            },
            "negativos": controles_negativos,
        },
    }

    print("PARTE A:", "OK" if not failures else "FALLO")
    if failures:
        print("FALLOS:", failures)
    print("checks:", len(checks), "ok:", sum(1 for c in checks if c["ok"]))
    print("fuerza bruta: casos_x0=", bf["x0_cases"],
          "internos_e_no_cero=", bf["internal_e_nonzero"],
          "max_incidencias=", bf["max_distinct_incidence_e_nonzero"],
          "B>2p_casos=", bf["B_gt_2p_x0_cases"],
          "B>2p_internos=", bf["B_gt_2p_internal_total"])
    print("cota_bajas=", fd(low_bound), ">", fd(GAP_CAP))
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
