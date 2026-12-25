#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Independent blind verifier for Erdos #256 (distinct-exponent bound f*(n)).

No third-party modules; pure standard library.  Exact rational checks use
fractions.Fraction; the Fourier integral uses composite Gauss-Legendre
quadrature after an analytic symmetry reduction and the smooth substitution
t = (pi/2) u^10; Lemma 4 enumerates all 2^n paired subsets with exact rational
weights; the empirical large-n check uses a precomputed log-magnitude table
on dense roots of unity.

Corrected/sharpened theorem verified here:
  L(n) = log(pi*e*n*(3n+1)) + 1/2,
  C(n) = sqrt((pi^2/12)*(2n+1)*L(n)) + log 2,
with lambda range (0, 0.81], exact Case 1 threshold n >= 41, Case 2 range
2 <= n <= 40, and asymptotic C(n)/sqrt(n log n) -> pi/sqrt(3).
"""
from __future__ import annotations

import argparse
import json
import math
import operator
import random
import statistics
import sys
import time
from fractions import Fraction
from pathlib import Path

PI = math.pi
TWO_PI = 2.0 * PI
LN2 = math.log(2.0)
EULER_E = math.e

failures: list[str] = []
checks: list[dict] = []


def require(cond: bool, label: str, detail=None) -> bool:
    ok = bool(cond)
    checks.append({"label": label, "ok": ok, "detail": detail})
    if not ok:
        failures.append(f"{label}: {detail}")
    return ok


def L_of(n: int) -> float:
    return math.log(PI * EULER_E * n * (3 * n + 1)) + 0.5


def C_of(n: int) -> float:
    return math.sqrt((PI * PI / 12.0) * (2 * n + 1) * L_of(n)) + LN2


def lambda_star(n: int) -> float:
    return math.sqrt(L_of(n) / ((PI * PI / 24.0) * (n + 0.5)))


def c0_gamma(lam: float) -> float:
    return math.gamma(1.0 + lam) / (math.gamma(1.0 + lam / 2.0) ** 2)


def c0_lgamma(lam: float) -> float:
    return math.exp(math.lgamma(1.0 + lam) - 2.0 * math.lgamma(1.0 + lam / 2.0))


# ---------------------------------------------------------------------------
# Lemma 1
# ---------------------------------------------------------------------------

def check_lemma1() -> dict:
    rng = random.Random(20261225)
    exact_trials = 0
    exact_weight_checks = 0
    observed_degrees = []
    max_deg_violation = 0
    for n in range(1, 51):
        N = 2 * n + 1
        w = [Fraction(0)] * (2 * n + 1)
        for a in range(1, 2 * n + 1):
            w[a] = Fraction(N - a, N)
        # exact normalization
        for a in range(1, n + 1):
            if w[a] + w[N - a] != 1:
                require(False, "lemma1_pair_sum_fraction", {"n": n, "a": a})
            exact_weight_checks += 1
        s = sum(w[1:], Fraction(0))
        if s != Fraction(n):
            require(False, "lemma1_total_weight_fraction", {"n": n, "sum": str(s)})
        # extremes + random paired realizations
        realizations = [list(range(1, n + 1)), list(range(n + 1, 2 * n + 1))]
        for _ in range(6):
            S = []
            for a in range(1, n + 1):
                if rng.random() < float(w[a]):
                    S.append(a)
                else:
                    S.append(N - a)
            realizations.append(S)
        lo = n * (n + 1) // 2
        hi = n * (3 * n + 1) // 2
        for S in realizations:
            exact_trials += 1
            if len(S) != n or len(set(S)) != n:
                require(False, "lemma1_cardinality", {"n": n, "S": S})
            for x in S:
                if not (1 <= x <= 2 * n):
                    require(False, "lemma1_range", {"n": n, "x": x})
            for a in range(1, n + 1):
                cnt = int(a in S) + int((N - a) in S)
                if cnt != 1:
                    require(False, "lemma1_exact_one_pair", {"n": n, "a": a, "S": S})
            D = sum(S)
            observed_degrees.append(D)
            if not (lo <= D <= hi):
                max_deg_violation = max(max_deg_violation, max(lo - D, D - hi))
                require(False, "lemma1_degree_bounds", {"n": n, "D": D, "lo": lo, "hi": hi})
    require(not failures, "lemma1_exact_fraction_checks", {
        "n_range": "1..50", "pair_weight_checks": exact_weight_checks,
        "realizations_checked": exact_trials,
    })

    # Fine numerical Fejer polynomial minimum
    fejer_num = {}
    for n in (2, 5, 10, 50, 200):
        N = 2 * n + 1
        ws = [1.0 - a / N for a in range(1, 2 * n + 1)]
        M = max(8192, 40 * N)
        min_val = float("inf")
        arg = 0.0
        for j in range(M):
            phi = TWO_PI * j / M
            val = math.fsum(ws[a - 1] * math.cos((a * phi) % TWO_PI)
                            for a in range(1, 2 * n + 1))
            if val < min_val:
                min_val = val
                arg = phi
        # Exact Fejer zeros phi = 2 pi k / N (value -1/2), reduced safely
        for k in range(N):
            val = math.fsum(ws[a - 1] * math.cos(TWO_PI * ((a * k) % N) / N)
                            for a in range(1, 2 * n + 1))
            if val < min_val:
                min_val = val
                arg = TWO_PI * k / N
        fejer_num[str(n)] = {
            "grid_points": M + N,
            "min_value": min_val,
            "argmin": arg,
            "lower_bound_target": -0.5,
            "margin_above_minus_half_minus_1e-12": min_val - (-0.5 - 1e-12),
        }
        require(min_val >= -0.5 - 1e-12, f"lemma1_fejer_numeric_n{n}",
                {"min": min_val, "threshold": -0.5 - 1e-12})
    return {
        "exact_fraction": {
            "n_range": [1, 50],
            "weight_pair_checks": exact_weight_checks,
            "realizations_checked": exact_trials,
            "degree_observed_min": min(observed_degrees),
            "degree_observed_max": max(observed_degrees),
            "max_degree_bound_violation": max_deg_violation,
        },
        "numeric_fejer_min": fejer_num,
    }


def check_negative_control_1() -> dict:
    rng_not_needed = None
    out = {}
    for n in (2, 5, 10, 50, 200):
        N = 2 * n + 1
        M = max(8192, 32 * N)
        def f(phi: float) -> float:
            return 0.5 * math.fsum(
                math.cos((a * phi) % TWO_PI) for a in range(1, 2 * n + 1)
            )
        min_val = float("inf")
        arg = 0.0
        for j in range(M):
            phi = TWO_PI * j / M
            val = f(phi)
            if val < min_val:
                min_val = val
                arg = phi
        # golden-section local refinement around the best grid point
        step = TWO_PI / M
        left = max(0.0, arg - 2.0 * step)
        right = arg + 2.0 * step
        gr = (math.sqrt(5.0) - 1.0) / 2.0
        x1 = right - gr * (right - left)
        x2 = left + gr * (right - left)
        f1, f2 = f(x1), f(x2)
        for _ in range(70):
            if f1 < f2:
                right = x2
                x2 = x1
                f2 = f1
                x1 = right - gr * (right - left)
                f1 = f(x1)
            else:
                left = x1
                x1 = x2
                f1 = f2
                x2 = left + gr * (right - left)
                f2 = f(x2)
        refined = f(0.5 * (left + right))
        if refined < min_val:
            min_val = refined
            arg = 0.5 * (left + right)
        threshold = -0.55 if n >= 5 else -0.5
        require(min_val < threshold, f"neg_control_1_n{n}",
                {"min": min_val, "threshold": threshold})
        out[str(n)] = {
            "grid_points": M,
            "min_value": min_val,
            "argmin": arg,
            "violates_minus_half_by": -0.5 - min_val,
            "strict_negative_control_threshold": threshold,
        }
    return out


# ---------------------------------------------------------------------------
# Lemma 2
# ---------------------------------------------------------------------------

def gauss_legendre(n: int):
    xs = [0.0] * n
    ws = [0.0] * n
    m = (n + 1) // 2
    for i in range(1, m + 1):
        z = math.cos(PI * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p1 = 1.0
            p2 = 0.0
            for j in range(1, n + 1):
                p3 = p2
                p2 = p1
                p1 = ((2 * j - 1) * z * p2 - (j - 1) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            z_new = z - p1 / pp
            if abs(z_new - z) < 1e-15:
                z = z_new
                break
            z = z_new
        # recompute for accurate weight
        p1 = 1.0
        p2 = 0.0
        for j in range(1, n + 1):
            p3 = p2
            p2 = p1
            p1 = ((2 * j - 1) * z * p2 - (j - 1) * p3) / j
        pp = n * (z * p1 - p2) / (z * z - 1.0)
        w = 2.0 / ((1.0 - z * z) * pp * pp)
        xs[i - 1] = -z
        xs[n - i] = z
        ws[i - 1] = w
        ws[n - i] = w
    return xs, ws


GL_X, GL_W = gauss_legendre(40)
GL_PANELS = 12
QUAD_POWER = 10


def fourier_coeff_quad(lam: float, k: int) -> float:
    # c_k(lam) = 2^lam * p * int_0^1 sin((pi/2) u^p)^lam cos(k pi u^p) u^(p-1) du
    p = float(QUAD_POWER)
    factor = (2.0 ** lam) * p
    acc = 0.0
    for panel in range(GL_PANELS):
        a = panel / GL_PANELS
        b = (panel + 1) / GL_PANELS
        mid = 0.5 * (a + b)
        half = 0.5 * (b - a)
        for x, w in zip(GL_X, GL_W):
            u = mid + half * x
            if u <= 0.0:
                continue
            up = u ** QUAD_POWER
            t = 0.5 * PI * up
            s = math.sin(t)
            val = (s ** lam) if s > 0.0 else 0.0
            if k != 0:
                val *= math.cos(k * PI * up)
            val *= u ** (QUAD_POWER - 1)
            acc += half * w * val
    return factor * acc


def log_gamma_ratio_large(k: float, a: float, b: float) -> float:
    """log Gamma(k+a) - log Gamma(k+b), Stirling expansion to O(k^-3)."""
    b2a = a * a - a + 1.0 / 6.0
    b2b = b * b - b + 1.0 / 6.0
    b3a = a ** 3 - 1.5 * a * a + 0.5 * a
    b3b = b ** 3 - 1.5 * b * b + 0.5 * b
    b4a = a ** 4 - 2.0 * a ** 3 + a * a - 1.0 / 30.0
    b4b = b ** 4 - 2.0 * b ** 3 + b * b - 1.0 / 30.0
    return ((a - b) * math.log(k)
            + (b2a - b2b) / (2.0 * k)
            - (b3a - b3b) / (6.0 * k * k)
            + (b4a - b4b) / (12.0 * k ** 3))


def asym_residual_large(lam: float, K: int) -> float:
    k = float(K + 1)
    logA = (math.lgamma(1.0 + lam)
            + math.log(math.sin(PI * lam / 2.0)) - math.log(PI))
    lr = log_gamma_ratio_large(k, -lam / 2.0, 1.0 + lam / 2.0)
    abs_c = math.exp(logA + lr)
    return (2.0 / lam) * (k + lam / 2.0) * abs_c


def check_lemma2() -> tuple[dict, dict]:
    lambdas = [0.1, 0.25, 0.5, 0.8, 1.0, 1.5]
    Kmax = 200_000
    Kmarks = [12, 100, 1000, 10000, 100000]
    K_huge = 10 ** 30
    out = {}
    max_c0_err = 0.0
    max_rec_resid = 0.0
    max_quad_rec_err = 0.0
    max_tail_identity_err = 0.0
    all_negative = True
    for lam in lambdas:
        quad = [fourier_coeff_quad(lam, k) for k in range(13)]
        c0f = c0_gamma(lam)
        rec = [c0f]
        for k in range(0, 12):
            rec.append((k - lam / 2.0) / (k + 1.0 + lam / 2.0) * rec[-1])
        err_c0 = abs(quad[0] - c0f)
        max_c0_err = max(max_c0_err, err_c0)
        require(err_c0 < 1e-11, f"lemma2_c0_quad_formula_lam{lam}", {"err": err_c0})
        rec_quad_resids = []
        for k in range(0, 12):
            r = abs((k + 1.0 + lam / 2.0) * quad[k + 1]
                    - (k - lam / 2.0) * quad[k])
            rec_quad_resids.append(r)
            max_rec_resid = max(max_rec_resid, r)
        require(max(rec_quad_resids) < 1e-10,
                f"lemma2_recurrence_quad_lam{lam}", {"max_resid": max(rec_quad_resids)})
        err_rec = max(abs(quad[k] - rec[k]) for k in range(13))
        max_quad_rec_err = max(max_quad_rec_err, err_rec)
        require(err_rec < 1e-10, f"lemma2_quad_vs_generated_lam{lam}", {"max_err": err_rec})
        neg_ok = all(quad[k] < 0.0 for k in range(1, 13))
        all_negative = all_negative and neg_ok
        require(neg_ok, f"lemma2_negative_coeffs_lam{lam}",
                {"max_coeff_k_ge_1": max(quad[1:])})
        # Partial sums by recurrence up to Kmax and telescoping tail identity
        ck = rec[1]
        S = 0.0
        partial = {}
        mark_idx = 0
        for k in range(1, Kmax + 1):
            S += abs(ck)
            cnext = (k - lam / 2.0) / (k + 1.0 + lam / 2.0) * ck
            if mark_idx < len(Kmarks) and k == Kmarks[mark_idx]:
                S2 = 2.0 * S
                residual = c0f - S2
                tail_formula = (2.0 / lam) * (k + 1.0 + lam / 2.0) * abs(cnext)
                terr = abs(residual - tail_formula)
                max_tail_identity_err = max(max_tail_identity_err, terr)
                partial[str(k)] = {
                    "partial_2sum_abs": S2,
                    "residual_to_c0": residual,
                    "tail_formula": tail_formula,
                    "tail_identity_err": terr,
                }
                mark_idx += 1
            ck = cnext
        # verify residual decreases and tail formula matches; 2sum increases
        prev_S2 = -1.0
        prev_res = float("inf")
        for k in Kmarks:
            rec_k = partial[str(k)]
            require(rec_k["partial_2sum_abs"] > prev_S2,
                    f"lemma2_partial_increases_lam{lam}_K{k}")
            require(0.0 < rec_k["residual_to_c0"] < prev_res,
                    f"lemma2_residual_decreases_positive_lam{lam}_K{k}",
                    {"residual": rec_k["residual_to_c0"]})
            prev_S2 = rec_k["partial_2sum_abs"]
            prev_res = rec_k["residual_to_c0"]
        # asymptotic evaluation at huge K (validated against recurrence at K=100000)
        huge_res = asym_residual_large(lam, K_huge)
        last_res = partial[str(Kmarks[-1])]["residual_to_c0"]
        # validate asymptotic formula at K=10000
        asym_10k = asym_residual_large(lam, 10000)
        rec_10k = partial["10000"]["residual_to_c0"]
        require(abs(asym_10k - rec_10k) < 1e-6,
                f"lemma2_asym_formula_check_lam{lam}",
                {"asym_10k": asym_10k, "rec_10k": rec_10k})
        require(0.0 < huge_res < last_res,
                f"lemma2_convergence_huge_K_lam{lam}",
                {"huge_res": huge_res, "res_1e5": last_res})
        out[str(lam)] = {
            "c0_quad": quad[0],
            "c0_formula": c0f,
            "c0_err": err_c0,
            "coeffs_k0_to_12_quad": quad,
            "recurrence_resid_max": max(rec_quad_resids),
            "max_quad_vs_recurrence_err": err_rec,
            "all_ck_negative_for_k_ge_1": neg_ok,
            "partial_sums": partial,
            "residual_asym_K_1e30": huge_res,
            "residual_at_K_1e5": last_res,
        }
    require(max_c0_err < 1e-11, "lemma2_max_c0_quad_error", {"max_err": max_c0_err})
    require(max_rec_resid < 1e-10, "lemma2_max_recurrence_residual", {"max": max_rec_resid})
    require(max_quad_rec_err < 1e-10, "lemma2_max_quad_vs_recurrence", {"max": max_quad_rec_err})
    require(max_tail_identity_err < 1e-7, "lemma2_tail_identity", {"max_err": max_tail_identity_err})

    # Negative control 2: lambda = 2.5 not in (0,2)
    lam_bad = 2.5
    c2_quad = fourier_coeff_quad(lam_bad, 2)
    c0_bad = c0_gamma(lam_bad)
    c1_bad = (-(lam_bad / 2.0) / (1.0 + lam_bad / 2.0)) * c0_bad
    c2_rec = ((1.0 - lam_bad / 2.0) / (2.0 + lam_bad / 2.0)) * c1_bad
    require(c2_quad > 0.05, "neg_control_2_c2_quad_positive",
            {"lambda": lam_bad, "c2_quad": c2_quad})
    require(c2_rec > 0.05, "neg_control_2_c2_recurrence_positive",
            {"lambda": lam_bad, "c2_rec": c2_rec})
    require(abs(c2_quad - c2_rec) < 1e-10, "neg_control_2_quad_matches_recurrence",
            {"c2_quad": c2_quad, "c2_rec": c2_rec})
    neg2 = {
        "lambda": lam_bad,
        "c0_formula": c0_bad,
        "c1_recurrence": c1_bad,
        "c2_quadrature": c2_quad,
        "c2_recurrence": c2_rec,
        "c2_positive_breaks_sign_definiteness": c2_quad > 0.0,
    }
    return out, neg2


# ---------------------------------------------------------------------------
# Lemma 3
# ---------------------------------------------------------------------------

def zeta_approx(m: int) -> float:
    if m == 2:
        return PI * PI / 6.0
    N = 2000
    s = math.fsum(k ** (-m) for k in range(1, N + 1))
    # Euler-Maclaurin tail sum_{k=N+1}^inf k^{-m}
    nf = float(N)
    tail = (nf ** (1 - m)) / (m - 1.0)
    tail -= 0.5 * (nf ** (-m))
    tail += (m / 12.0) * (nf ** (-m - 1))
    tail -= (m * (m + 1) * (m + 2) / 720.0) * (nf ** (-m - 3))
    tail += (m * (m + 1) * (m + 2) * (m + 3) * (m + 4) / 30240.0) * (nf ** (-m - 5))
    return s + tail


def check_lemma3() -> dict:
    zetas = {m: zeta_approx(m) for m in range(2, 31)}
    u = {m: zetas[m] / m * (1.0 - 2.0 ** (1 - m)) for m in range(2, 31)}
    diffs = [u[m] - u[m + 1] for m in range(2, 30)]
    min_diff = min(diffs)
    require(all(d > 0.0 for d in diffs), "lemma3_u_strictly_decreasing",
            {"min_diff": min_diff, "argmin_m": 2 + diffs.index(min_diff)})
    u2, u3, u4 = u[2], u[3], u[4]
    z3 = zetas[3]
    a1 = u2 < 0.4113
    a2 = z3 > 1.2012
    a3 = u3 > 0.3003
    a4 = u4 < 0.2368
    prod = (EULER_E - 2.0) * u2 * u2
    a5 = prod < 0.1216
    LAM_MAX = 0.81
    combo = -u3 + (u4 + prod) * LAM_MAX
    a6 = combo < -0.00999 < 0.0
    # x = log c0(lambda) satisfies 0 < x <= u2 * lambda^2 <= u2 * 0.81^2
    x_upper_exact = u2 * LAM_MAX * LAM_MAX
    x_upper_bound = 0.4113 * LAM_MAX * LAM_MAX
    x_lower = u2 * LAM_MAX * LAM_MAX - u3 * LAM_MAX ** 3
    a7 = x_upper_bound < 0.27 < 1.0
    require(a1, "lemma3_u2_lt_0.4113", {"u2": u2})
    require(a2, "lemma3_zeta3_gt_1.2012", {"zeta3": z3})
    require(a3, "lemma3_u3_gt_0.3003", {"u3": u3})
    require(a4, "lemma3_u4_lt_0.2368", {"u4": u4})
    require(a5, "lemma3_e_minus_2_u2sq_lt_0.1216", {"value": prod})
    require(a6, "lemma3_final_combo_lt_-0.00999", {"value": combo})
    require(x_upper_exact < 0.27, "lemma3_x_upper_exact_lt_0.27",
            {"x_upper": x_upper_exact})
    require(a7, "lemma3_x_bound_0.4113_times_0.6561_lt_0.27_lt_1",
            {"x_upper_bound": x_upper_bound})
    require(x_lower > 0.0, "lemma3_x_lower_positive", {"x_lower": x_lower})
    # dense lambda grids
    grids = {}
    for name, top in (("to_0.81", 0.81), ("to_2.0", 2.0)):
        min_margin = float("inf")
        arg = 0.0
        worst_c0 = 0.0
        max_lam_seen = 0.0
        for j in range(1, 1001):
            lam = top * j / 1000.0
            max_lam_seen = max(max_lam_seen, lam)
            c0 = c0_lgamma(lam)
            rhs = 1.0 + (PI * PI / 24.0) * lam * lam
            margin = rhs - c0
            if margin < min_margin:
                min_margin = margin
                arg = lam
                worst_c0 = c0
        require(min_margin > 0.0, f"lemma3_dense_grid_{name}",
                {"min_margin": min_margin, "lambda": arg})
        grids[name] = {
            "points": 1000,
            "lambda_min": top / 1000.0,
            "lambda_max": top,
            "lambda_max_seen": max_lam_seen,
            "min_margin": min_margin,
            "lambda_at_min_margin": arg,
            "c0_at_min_margin": worst_c0,
        }
    return {
        "u_m": {str(m): u[m] for m in range(2, 31)},
        "zeta_m": {str(m): zetas[m] for m in range(2, 31)},
        "min_u_decrease_diff": min_diff,
        "lambda_range": "(0, 0.81]",
        "elementary_bounds": {
            "u2": u2, "u2_lt_0.4113": a1,
            "zeta3": z3, "zeta3_gt_1.2012": a2,
            "u3": u3, "u3_gt_0.3003": a3,
            "u4": u4, "u4_lt_0.2368": a4,
            "(e-2)u2^2": prod, "prod_lt_0.1216": a5,
            "-u3+(u4+(e-2)u2^2)*0.81": combo,
            "combo_lt_-0.00999": a6,
            "x_upper_exact": x_upper_exact,
            "x_upper_from_0.4113_bound": x_upper_bound,
            "x_upper_bound_lt_0.27": a7,
            "0.27_lt_1": True,
            "x_lower_at_0.81": x_lower,
        },
        "dense_grids": grids,
    }


# ---------------------------------------------------------------------------
# Lemma 4 (complete enumeration)
# ---------------------------------------------------------------------------

def build_500_angles(n: int) -> list[float]:
    specials = [0.0, PI, TWO_PI / 3.0, TWO_PI / 5.0, PI / (2.0 * n), TWO_PI]
    angles = []
    for s in specials:
        if not any(abs(s - t) < 1e-15 for t in angles):
            angles.append(s)
    j = 1
    while len(angles) < 500:
        cand = TWO_PI * j / 1000.0
        if cand < TWO_PI and not any(abs(cand - t) < 1e-15 for t in angles):
            angles.append(cand)
        j += 1
    angles.sort()
    return angles


def check_lemma4() -> dict:
    n_list = [2, 3, 4, 5, 6, 8, 10]
    lambdas = [0.2, 0.5, 0.81]
    max_eq_err = 0.0
    max_eq_err_where = None
    min_bound_margin = float("inf")
    min_bound_margin_where = None
    per_n = {}
    total_subsets = 0
    for n in n_list:
        N = 2 * n + 1
        angles = build_500_angles(n)
        assert len(angles) == 500
        # precompute |1-e^{ia theta}|^lam on table [lambda][a][theta]
        base_mag = []
        for a in range(1, 2 * n + 1):
            row = []
            for th in angles:
                s = math.sin(0.5 * a * th)
                mag = 2.0 * abs(s)
                if mag < 1e-14:
                    mag = 0.0
                row.append(mag)
            base_mag.append(row)
        pow_table = []
        for lam in lambdas:
            lt = []
            for a_idx in range(2 * n):
                lt.append([x ** lam if x > 0.0 else 0.0 for x in base_mag[a_idx]])
            pow_table.append(lt)
        w = [Fraction(N - a, N) for a in range(1, 2 * n + 1)]
        w_hi = [Fraction(N - (N - a), N) for a in range(1, n + 1)]  # = a/N? careful
        # For pair a (1..n): low exponent a has w_a=(N-a)/N, high exponent N-a has w_{N-a}=a/N.
        # Compute directly to avoid ambiguity.
        w_low = [Fraction(N - a, N) for a in range(1, n + 1)]
        w_high = [Fraction(N - (N - a), N) for a in range(1, n + 1)]
        E = [[0.0] * 500 for _ in lambdas]
        C = [[0.0] * 500 for _ in lambdas]  # Kahan compensation
        exact_weight_sum = Fraction(0)
        degree_lo = n * (n + 1) // 2
        degree_hi = n * (3 * n + 1) // 2
        for mask in range(1 << n):
            selected = []
            wt = Fraction(1)
            for bit in range(n):
                a = bit + 1
                if (mask >> bit) & 1:
                    selected.append(a)
                    wt *= w_low[bit]
                else:
                    selected.append(N - a)
                    wt *= w_high[bit]
            exact_weight_sum += wt
            if len(selected) != n or not (min(selected) >= 1 and max(selected) <= 2 * n):
                require(False, "lemma4_subset_structure", {"n": n, "mask": mask})
            D = sum(selected)
            if not (degree_lo <= D <= degree_hi):
                require(False, "lemma4_subset_degree", {"n": n, "mask": mask, "D": D})
            wf = float(wt)
            for li in range(len(lambdas)):
                terms = [1.0] * 500
                row_by_exp = pow_table[li]
                for a in selected:
                    ra = row_by_exp[a - 1]
                    terms = [x * y for x, y in zip(terms, ra)]
                Ei = E[li]
                Ci = C[li]
                for j in range(500):
                    val = wf * terms[j]
                    y = val - Ci[j]
                    t = Ei[j] + y
                    Ci[j] = (t - Ei[j]) - y
                    Ei[j] = t
        total_subsets += (1 << n)
        require(exact_weight_sum == Fraction(1, 1),
                f"lemma4_exact_weight_sum_n{n}",
                {"sum": str(exact_weight_sum), "subsets": 1 << n})
        # product formula
        max_diff_n = 0.0
        min_margin_n = float("inf")
        bound_values = []
        for li, lam in enumerate(lambdas):
            bound = math.exp((PI * PI / 24.0) * (n + 0.5) * lam * lam + 0.5)
            bound_values.append(bound)
            rhs = [1.0] * 500
            for bit in range(n):
                a = bit + 1
                wl = float(w_low[bit])
                wh = float(w_high[bit])
                ra = pow_table[li][a - 1]
                rb = pow_table[li][N - a - 1]
                rhs = [x * (wl * ya + wh * yb) for x, ya, yb in zip(rhs, ra, rb)]
            for j in range(500):
                diff = abs(E[li][j] - rhs[j])
                if diff > max_eq_err:
                    max_eq_err = diff
                    max_eq_err_where = {"n": n, "lambda": lam, "angle": angles[j]}
                if diff > max_diff_n:
                    max_diff_n = diff
                margin = bound - E[li][j]
                if margin < min_bound_margin:
                    min_bound_margin = margin
                    min_bound_margin_where = {
                        "n": n, "lambda": lam, "angle": angles[j],
                        "E": E[li][j], "bound": bound,
                    }
                if margin < min_margin_n:
                    min_margin_n = margin
                if not (E[li][j] <= bound):
                    require(False, f"lemma4_bound_n{n}_lam{lam}",
                            {"angle": angles[j], "E": E[li][j], "bound": bound})
        require(max_diff_n < 1e-12, f"lemma4_equality_n{n}",
                {"max_diff": max_diff_n})
        # confirm all required special angles present
        required_specials = {
            "0": 0.0, "pi": PI, "2pi/3": TWO_PI / 3.0,
            "2pi/5": TWO_PI / 5.0, "pi/(2n)": PI / (2.0 * n),
        }
        present = {k: any(abs(th - v) < 1e-15 for th in angles)
                   for k, v in required_specials.items()}
        require(all(present.values()), f"lemma4_special_angles_n{n}", present)
        per_n[str(n)] = {
            "subsets_enumerated": 1 << n,
            "angles": len(angles),
            "exact_weight_sum": str(exact_weight_sum),
            "max_equality_error": max_diff_n,
            "min_bound_margin": min_margin_n,
            "bounds_for_lambdas": dict(zip([str(x) for x in lambdas], bound_values)),
            "required_special_angles_present": present,
        }
    require(max_eq_err < 1e-12, "lemma4_global_max_equality_error",
            {"max_diff": max_eq_err, "where": max_eq_err_where})
    require(min_bound_margin > 0.0, "lemma4_global_bound_margin",
            {"min_margin": min_bound_margin, "where": min_bound_margin_where})
    return {
        "n_list": n_list,
        "lambdas": lambdas,
        "total_subsets_enumerated": total_subsets,
        "max_equality_error": max_eq_err,
        "max_equality_error_where": max_eq_err_where,
        "min_bound_margin": min_bound_margin,
        "min_bound_margin_where": min_bound_margin_where,
        "per_n": per_n,
    }


# ---------------------------------------------------------------------------
# Lemma 5 / main theorem cutoff and small-range checks
# ---------------------------------------------------------------------------

def check_cutoff_and_small() -> tuple[dict, dict]:
    # Exact Case 1 cutoff: lambda*(40) > 0.81 > lambda*(41).
    lambda40 = lambda_star(40)
    lambda41 = lambda_star(41)
    require(lambda40 > 0.81, "cutoff_lambda_star_40_gt_0.81",
            {"value": lambda40})
    require(lambda41 < 0.81, "cutoff_lambda_star_41_lt_0.81",
            {"value": lambda41})

    # h(n) = (6561 pi^2 / 240000)(n + 1/2) - L(n) > 0 for 41 <= n <= 10^5.
    h_coeff = 6561.0 * PI * PI / 240000.0
    require(h_coeff > 0.2698, "cutoff_h_coeff_gt_0.2698",
            {"h_coeff": h_coeff})
    endpoint_lhs = 0.2698 * 41.5
    require(endpoint_lhs > 11.196,
            "cutoff_endpoint_0.2698_times_41.5_gt_11.196",
            {"value": endpoint_lhs})
    require(11.196 > 11.179, "cutoff_endpoint_11.196_gt_11.179")
    L41 = L_of(41)
    require(11.179 > L41, "cutoff_endpoint_11.179_gt_L41", {"L41": L41})
    deriv_lb = h_coeff - 1.0 / 41.0 - 3.0 / 124.0
    require(deriv_lb > 0.221, "cutoff_h_derivative_41_gt_0.221",
            {"value": deriv_lb})
    h_min = float("inf")
    h_arg = None
    h41 = None
    for n in range(41, 100_001):
        h = h_coeff * (n + 0.5) - L_of(n)
        if n == 41:
            h41 = h
        if h < h_min:
            h_min = h
            h_arg = n
    require(h_min > 0.0, "h_positive_41_to_100000",
            {"min_h": h_min, "argmin": h_arg, "h41": h41})
    cutoff = {
        "lambda_range_case1": "(0, 0.81]",
        "lambda_star_40": lambda40,
        "lambda_star_41": lambda41,
        "lambda_star_40_gt_0.81": lambda40 > 0.81,
        "lambda_star_41_lt_0.81": lambda41 < 0.81,
        "h_coeff_6561_pi2_over_240000": h_coeff,
        "h_coeff_gt_0.2698": h_coeff > 0.2698,
        "endpoint_0.2698_times_41.5": endpoint_lhs,
        "endpoint_chain_0.2698*41.5_gt_11.196_gt_11.179_gt_L41":
            bool(endpoint_lhs > 11.196 > 11.179 > L41),
        "L41": L41,
        "h_derivative_lower_bound_at_41": deriv_lb,
        "h_derivative_lower_bound_gt_0.221": deriv_lb > 0.221,
        "h_41": h41,
        "h_min_41_to_100000": h_min,
        "h_min_arg": h_arg,
        "h_positive_all_41_to_100000": h_min > 0.0,
    }

    # Case 2: n log 2 < C(n) for every integer 2 <= n <= 40, with negative
    # control 41 log 2 > C(41) confirming n = 40 is the exact threshold.
    margins = {}
    min_margin = float("inf")
    min_n = None
    for n in range(2, 41):
        Cn = C_of(n)
        margin = Cn - n * LN2
        margins[str(n)] = margin
        if margin < min_margin:
            min_margin = margin
            min_n = n
        require(margin > 0.0, f"small_range_n{n}_margin_positive",
                {"C": Cn, "nlog2": n * LN2, "margin": margin})
    C41 = C_of(41)
    neg41_margin = 41 * LN2 - C41
    require(neg41_margin > 0.0,
            "negative_control_case2_41log2_gt_C41",
            {"C41": C41, "41log2": 41 * LN2, "margin": neg41_margin})
    require(margins["40"] > 0.0 and neg41_margin > 0.0,
            "case2_threshold_exact_at_40",
            {"margin_40": margins["40"], "margin_41_neg": neg41_margin})

    L2 = L_of(2)
    L40 = L_of(40)
    require(L2 > 5.28, "L2_gt_5.28", {"L2": L2})
    require(L40 > 11.129, "L40_gt_11.129", {"L40": L40})
    extremes = {}
    for n in (2, 10, 40, 41):
        extremes[str(n)] = {
            "L": L_of(n),
            "C": C_of(n),
            "n_log2": n * LN2,
            "margin_C_minus_nlog2": C_of(n) - n * LN2,
        }
    # Explicit endpoint checks from the concavity argument in the proof.
    c2_lb = math.sqrt((PI * PI / 12.0) * 5.0 * 5.28) + LN2
    c40_lb = math.sqrt((PI * PI / 12.0) * 81.0 * 11.129) + LN2
    require(c2_lb > 5.35, "proof_endpoint_C2_lower_bound_gt_5.35",
            {"value": c2_lb})
    require(5.35 > 1.39 > 2.0 * LN2,
            "proof_endpoint_2log2_lt_1.39_lt_5.35",
            {"two_log2": 2.0 * LN2})
    require(c40_lb > 27.92, "proof_endpoint_C40_lower_bound_gt_27.92",
            {"value": c40_lb})
    require(27.92 > 27.73 > 40.0 * LN2,
            "proof_endpoint_40log2_lt_27.73_lt_27.92",
            {"forty_log2": 40.0 * LN2})
    proof_endpoint_checks = {
        "x2": {
            "L2": L2, "L2_gt_5.28": L2 > 5.28,
            "C2_lower_bound": c2_lb,
            "C2_lower_bound_gt_5.35": c2_lb > 5.35,
            "chain_2log2_lt_1.39_lt_5.35": bool(5.35 > 1.39 > 2.0 * LN2),
        },
        "x40": {
            "L40": L40, "L40_gt_11.129": L40 > 11.129,
            "C40_lower_bound": c40_lb,
            "C40_lower_bound_gt_27.92": c40_lb > 27.92,
            "chain_40log2_lt_27.73_lt_27.92":
                bool(27.92 > 27.73 > 40.0 * LN2),
        },
    }
    small = {
        "range": [2, 40],
        "min_margin_all_2_to_40": min_margin,
        "min_margin_n": min_n,
        "L2": L2,
        "L40": L40,
        "extremes": extremes,
        "proof_endpoint_checks": proof_endpoint_checks,
        "negative_control_n41": {
            "C41": C41,
            "41_log2": 41 * LN2,
            "margin_41log2_minus_C41": neg41_margin,
            "41log2_gt_C41": neg41_margin > 0.0,
        },
        "margins_by_n": margins,
    }
    return cutoff, small


# ---------------------------------------------------------------------------
# Empirical Fejer-paired samples (n = 50, 100, 200)
# ---------------------------------------------------------------------------

def check_empirical() -> dict:
    rng = random.Random(170256)
    configs = {50: 4096, 100: 8192, 200: 16384}
    out = {}
    for n, Lgrid in configs.items():
        N = 2 * n + 1
        w = [1.0 - a / N for a in range(1, n + 1)]
        # base log magnitudes on L-th roots of unity
        base = [0.0] * Lgrid
        base[0] = float("-inf")
        for r in range(1, Lgrid):
            base[r] = math.log(2.0 * abs(math.sin(PI * r / Lgrid)))
        rows = []
        for a in range(1, 2 * n + 1):
            rows.append([base[(a * j) % Lgrid] for j in range(Lgrid)])
        log_M_samples = []
        for sample_idx in range(20):
            S = []
            for a in range(1, n + 1):
                if rng.random() < w[a - 1]:
                    S.append(a)
                else:
                    S.append(N - a)
            acc = [0.0] * Lgrid
            for a in S:
                acc = list(map(operator.add, acc, rows[a - 1]))
            logM = max(acc)
            log_M_samples.append(logM)
        min_logM = min(log_M_samples)
        med_logM = statistics.median(log_M_samples)
        max_logM = max(log_M_samples)
        Cn = C_of(n)
        asym = (PI / math.sqrt(3.0)) * math.sqrt(n * math.log(n))
        require(min_logM < Cn, f"empirical_min_below_C_n{n}",
                {"min_logM": min_logM, "C": Cn})
        require(min_logM < asym, f"empirical_min_below_asym_n{n}",
                {"min_logM": min_logM, "asym": asym})
        require(min_logM < 0.5 * Cn, f"empirical_min_far_below_C_n{n}",
                {"min_logM": min_logM, "threshold": 0.5 * Cn})
        require(min_logM < 0.75 * asym, f"empirical_min_far_below_asym_n{n}",
                {"min_logM": min_logM, "threshold": 0.75 * asym})
        out[str(n)] = {
            "samples": 20,
            "grid_angles_roots_of_unity": Lgrid,
            "log_M_min": min_logM,
            "log_M_median": med_logM,
            "log_M_max": max_logM,
            "C_n": Cn,
            "asymptotic_pi_over_sqrt3_sqrt_nlogn":
                (PI / math.sqrt(3.0)) * math.sqrt(n * math.log(n)),
            "margin_min_to_C": Cn - min_logM,
            "margin_min_to_asym": asym - min_logM,
            "ratio_min_to_C": min_logM / Cn,
            "ratio_min_to_asym": min_logM / asym,
            "log_M_samples": log_M_samples,
        }
    return out


# ---------------------------------------------------------------------------
# Asymptotic constant check: C(n) / sqrt(n log n) -> pi / sqrt(3)
# ---------------------------------------------------------------------------

def check_asymptotic() -> dict:
    target = PI / math.sqrt(3.0)
    specs = [
        (10 ** 4, 0.2),
        (10 ** 8, 0.1),
        (10 ** 16, 0.05),
    ]
    rows = {}
    prev_dev = None
    deviations = []
    for n, dev_bound in specs:
        Cn = C_of(n)
        base = math.sqrt(n * math.log(n))
        ratio = Cn / base
        dev = ratio - target
        deviations.append(dev)
        require(dev > 0.0, f"asym_ratio_above_pi_over_sqrt3_n{n}",
                {"ratio": ratio, "target": target, "dev": dev})
        require(dev < dev_bound, f"asym_ratio_deviation_lt_{dev_bound}_n{n}",
                {"ratio": ratio, "target": target, "dev": dev,
                 "bound": dev_bound})
        if prev_dev is not None:
            require(dev < prev_dev, f"asym_deviation_strictly_decreasing_at_n{n}",
                    {"prev_dev": prev_dev, "dev": dev})
        prev_dev = dev
        rows[str(n)] = {
            "n": n,
            "C_n": Cn,
            "sqrt_n_log_n": base,
            "ratio_C_over_sqrt_n_log_n": ratio,
            "target_pi_over_sqrt3": target,
            "deviation_from_target": dev,
            "abs_deviation": abs(dev),
            "deviation_bound": dev_bound,
            "ratio_gt_target": ratio > target,
        }
    return {
        "target_pi_over_sqrt3": target,
        "evaluations": rows,
        "deviations_strictly_decreasing": bool(
            deviations[1] < deviations[0] and deviations[2] < deviations[1]),
        "limit_statement": "C(n)/sqrt(n*log n) -> pi/sqrt(3)",
    }


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> int:
    parser = argparse.ArgumentParser(
        description="Independent blind verifier for Erdos #256 (f*(n) upper bound)."
    )
    parser.add_argument(
        "--json",
        type=Path,
        default=None,
        help="Optional path to write the full structured JSON verification report.",
    )
    args = parser.parse_args()
    t0 = time.perf_counter()
    report = {
        "ok": False,
        "script": Path(__file__).name,
        "python_version": sys.version,
        "definitions": {
            "N": "2n+1",
            "w_a": "1 - a/N = (N-a)/N",
            "L(n)": "log(pi*e*n*(3n+1)) + 1/2",
            "A(n)": "(pi^2/24)*(n+1/2) = (pi^2/48)*(2n+1)",
            "lambda_star(n)": "sqrt(L(n)/A(n))",
            "C(n)": "sqrt((pi^2/12)*(2n+1)*L(n)) + log 2",
            "lambda_range": "(0, 0.81]",
            "case1_range": "n >= 41",
            "case2_range": "2 <= n <= 40",
        },
    }
    report["lemma1"] = check_lemma1()
    report["negative_control_1"] = check_negative_control_1()
    lemma2, neg2 = check_lemma2()
    report["lemma2"] = lemma2
    report["negative_control_2"] = neg2
    report["lemma3"] = check_lemma3()
    report["lemma4"] = check_lemma4()
    cutoff, small = check_cutoff_and_small()
    report["cutoff_and_h"] = cutoff
    report["main_theorem_small_range"] = small
    report["asymptotic"] = check_asymptotic()
    report["empirical_samples"] = check_empirical()
    report["checks_total"] = len(checks)
    report["checks_failed"] = len(failures)
    report["failures"] = failures
    report["ok"] = len(failures) == 0
    report["elapsed_s"] = round(time.perf_counter() - t0, 6)
    if args.json is not None:
        args.json.write_text(
            json.dumps(report, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
    summary = {
        "ok": report["ok"],
        "checks_total": len(checks),
        "checks_failed": len(failures),
        "failures": failures[:10],
        "elapsed_s": report["elapsed_s"],
    }
    if args.json is not None:
        summary["result_json"] = str(args.json)
    print(json.dumps(summary, ensure_ascii=False))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
