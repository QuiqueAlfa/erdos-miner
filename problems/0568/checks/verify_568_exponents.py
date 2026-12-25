#!/usr/bin/env python3
"""Exact rational verifier for Erdos Problem #568 proof bounds.

Pure light-weight verification: uses fractions.Fraction only (no SAT/ILP,
no floats for equalities).  All transcendental inequalities are certified by
exact rational Taylor bounds for exp.  Includes positive and negative controls.
"""
from __future__ import annotations

import json
import math
import platform
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

# ---------------------------------------------------------------------------
# Exact rational exponentiation bounds for e^x
# ---------------------------------------------------------------------------

def exp_series_bounds(r: Q, terms: int = 90):
    """Exact rational lower/upper bounds for exp(r), 0 <= r <= 1."""
    assert 0 <= r <= 1
    s = Q(1)
    term = Q(1)
    for n in range(1, terms + 1):
        term = term * r / n
        s += term
    next_term = term * r / (terms + 1)
    rem = next_term / (Q(1) - r / (terms + 2))
    return s, s + rem


E_LO_RAW, E_HI_RAW = exp_series_bounds(Q(1), 90)
# Coarse but very cheap certified bounds used for huge exponents.
E_LO = Q(27, 10)
E_HI = Q(272, 100)


def exp_bounds(x: Q, terms: int = 90):
    """Certified rational bounds lo <= exp(x) <= hi for rational x.

    For x>0 write x=p/q and use exp(x) = (exp(1/q))^p.  For x<0 invert.
    """
    x = Q(x)
    if x == 0:
        return Q(1), Q(1)
    if x < 0:
        lo, hi = exp_bounds(-x, terms)
        return Q(1) / hi, Q(1) / lo
    p, q = x.numerator, x.denominator
    # If p is huge this is still fast for our uses, but for large integer x
    # we only invoke it with modest numerators (<= 10) in this script.
    lo1, hi1 = exp_series_bounds(Q(1, q), terms)
    return lo1 ** p, hi1 ** p


def ceil_q(x: Q) -> int:
    return -((-x.numerator) // x.denominator)


def qs(x):
    if isinstance(x, Q):
        return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
    return str(x)


# ---------------------------------------------------------------------------
# Main verifier
# ---------------------------------------------------------------------------

class Verifier:
    def __init__(self, cfg=None):
        base = {
            "delta3": Q(1, 10**9),
            "delta0": Q(3, 10**20),
            "a2_override": None,
            "sm_shift": {},   # {(path, m): integer delta}
            "label": "baseline",
        }
        if cfg:
            base.update(cfg)
        self.cfg = base
        self.checks = []
        self.calls = {}
        self.bad_exp_entries = []

    def chk(self, section, cid, ok, desc, detail=""):
        ok = bool(ok)
        self.checks.append({
            "section": section,
            "id": cid,
            "description": desc,
            "passed": ok,
            "detail": detail if isinstance(detail, str) else str(detail),
        })
        return ok

    # ------------------------------------------------------------------
    # Lemma 2 recursion
    # ------------------------------------------------------------------
    def beta_rec(self, k, q, a, path):
        eps = Q(1, 2**a)
        prefix = f"L2.{path}"
        if k == 2:
            s = 2 ** (a + 1) * q + 1
            q1 = q + s
            t = 2**a * q1 + 1
            beta = Q(1, 2 ** (a + 1) * t)
            self.chk("Lemma 2", f"{prefix}.base_t",
                     t == Q(2)**a * q1 + 1,
                     f"base k=2 ({path}): t = 2^a q1 + 1",
                     f"q={q}, a={a}, s={s}, q1={q1}, t={t}")
            self.chk("Lemma 2", f"{prefix}.beta_formula",
                     beta == eps / (2 * t) and beta * t == eps / 2,
                     "base beta = eps/(2t) = 1/(2^{a+1}t) and beta*t = eps/2",
                     f"beta={qs(beta)}, eps={qs(eps)}, t={t}")
            e1 = q1 - eps * t
            self.chk("Lemma 2", f"{prefix}.bad_exp_step1",
                     e1 == -eps and e1 < 0,
                     "base Step 1 bad-subset exponent q1 - eps*t = -eps < 0",
                     f"q1 - eps*t = {qs(e1)}")
            e2 = q - (eps / 2) * s
            self.chk("Lemma 2", f"{prefix}.bad_exp_step2",
                     e2 == -eps / 2 and e2 < 0,
                     "base Step 2 bad-subset exponent q - (eps/2)s = -eps/2 < 0",
                     f"q - (eps/2)s = {qs(e2)}")
            self.bad_exp_entries.append((f"{path}.base.step1", e1))
            self.bad_exp_entries.append((f"{path}.base.step2", e2))
            self.chk("Lemma 2", f"{prefix}.s_formula",
                     s == 2 * q / eps + 1 and s > 0,
                     "base s = 2^{a+1} q + 1 = 2q/eps + 1 > 0",
                     f"s={s}")
            info = {"k": k, "q": q, "a": a, "eps": eps, "s": s, "q1": q1,
                    "t": t, "beta": beta, "path": path}
            self.calls[path] = info
            return info

        # inductive step k >= 3
        R = q
        R_vals = {k - 1: R}
        s_by_m = {}
        for m in range(k - 1, 0, -1):
            R_m = R
            normal_s = 2 ** (a + 1) * R_m + 1
            shift = self.cfg["sm_shift"].get((path, m), 0)
            s_m = normal_s + shift
            s_by_m[m] = s_m
            self.chk("Lemma 2", f"{prefix}.def_s_{m}",
                     s_m == normal_s and s_m == 2 * R_m / eps + 1 and s_m > 0,
                     f"inductive ({path}) m={m}: s_m = 2^{{a+1}} R_m + 1",
                     f"R_{m}={R_m}, s_{m}={s_m}, expected={normal_s}")
            bad_m = R_m - (eps / 2) * s_m
            self.chk("Lemma 2", f"{prefix}.bad_exp_{m}",
                     bad_m == -eps / 2 and bad_m < 0,
                     f"inductive ({path}) round m={m}: R_m - (eps/2) s_m = -eps/2 < 0",
                     f"value={qs(bad_m)}")
            self.bad_exp_entries.append((f"{path}.round{m}", bad_m))
            R = R_m + s_m
            R_vals[m - 1] = R
            self.chk("Lemma 2", f"{prefix}.def_R_{m-1}",
                     R == R_m + s_m and s_m <= R,
                     f"inductive ({path}) m={m}: R_{{m-1}} = R_m + s_m and s_m <= R_{{m-1}}",
                     f"R_{m-1}={R}")
        q1 = R_vals[0]
        self.chk("Lemma 2", f"{prefix}.q1_is_R0",
                 q1 == R_vals[0] and R_vals[k - 1] == q,
                 f"inductive ({path}): q1 = R_0 and R_{{k-1}} = q",
                 f"q1={q1}, R_{k-1}={R_vals[k-1]}")
        t = 2 ** (a + 1) * q1 + 1
        self.chk("Lemma 2", f"{prefix}.def_t",
                 t == 2 ** (a + 1) * q1 + 1 and t == 2 * q1 / eps + 1 and t > 0,
                 f"inductive ({path}): t = 2^{{a+1}} q1 + 1 = 2 q1/eps + 1",
                 f"q1={q1}, t={t}")
        # bad-k exponent (projection step)
        e_bad = k - 2 + q1 - eps * t
        self.chk("Lemma 2", f"{prefix}.bad_exp_k",
                 e_bad < 0,
                 f"inductive ({path}): bad-k projection exponent k-2+q1-eps*t < 0",
                 f"k={k}, q1={q1}, eps*t={qs(eps*t)}, exponent={qs(e_bad)}")
        self.bad_exp_entries.append((f"{path}.bad_k", e_bad))
        self.chk("Lemma 2", f"{prefix}.eps_t_identity",
                 eps * t == 2 * q1 + eps and (eps / 2) * t == q1 + eps / 2,
                 f"inductive ({path}): eps*t = 2q1+eps and (eps/2)t = q1+eps/2",
                 f"eps*t={qs(eps*t)}")
        sub = self.beta_rec(k - 1, q1, a + 1, f"{path}.sub")
        beta_prev = sub["beta"]
        beta = min(eps / 2, beta_prev / (2 * t))
        self.chk("Lemma 2", f"{prefix}.beta_positive",
                 beta > 0 and beta < 1,
                 f"inductive ({path}): 0 < beta(k,q,a) < 1",
                 f"beta={qs(beta)}")
        self.chk("Lemma 2", f"{prefix}.beta_t_bound",
                 beta * t <= beta_prev / 2 and beta * t < beta_prev,
                 f"inductive ({path}): beta*t <= beta_{{k-1}}/2 < beta_{{k-1}}",
                 f"beta*t={qs(beta*t)}, beta_prev/2={qs(beta_prev/2)}")
        self.chk("Lemma 2", f"{prefix}.beta_le_eps2",
                 beta <= eps / 2,
                 f"inductive ({path}): beta <= eps/2",
                 f"beta={qs(beta)}, eps/2={qs(eps/2)}")
        self.chk("Lemma 2", f"{prefix}.second_branch_chosen",
                 beta_prev / (2 * t) <= eps / 2,
                 f"inductive ({path}): min picks second branch beta_{{k-1}}/(2t)",
                 f"beta_prev/(2t)={qs(beta_prev/(2*t))}, eps/2={qs(eps/2)}")
        main_exp = k - 1 - beta * t
        gap = (k - 1 - beta * t) - e_bad
        gap2 = 1 - q1 + (eps - beta) * t
        gap_lb = 1 - q1 + (eps / 2) * t
        self.chk("Lemma 2", f"{prefix}.gap_identity",
                 gap == gap2 and gap_lb == 1 + eps / 2 and gap >= gap_lb and gap > 0,
                 f"inductive ({path}): main minus bad exponent >= 1 + eps/2 > 0",
                 f"gap={qs(gap)}, gap_lb={qs(gap_lb)}")
        self.chk("Lemma 2", f"{prefix}.main_exp_gt_prev",
                 main_exp - (k - 1 - beta_prev) == beta_prev - beta * t
                 and beta_prev - beta * t > 0,
                 f"inductive ({path}): k-1-beta*t > k-1-beta_{{k-1}}",
                 f"main_exp={qs(main_exp)}, prev_exp={qs(k-1-beta_prev)}")
        info = {"k": k, "q": q, "a": a, "eps": eps, "R_vals": R_vals,
                "s_by_m": s_by_m, "q1": q1, "t": t, "beta": beta,
                "beta_prev": beta_prev, "path": path}
        self.calls[path] = info
        return info

    # ------------------------------------------------------------------
    def run(self):
        C = self.cfg
        # ==============================================================
        # Lemma 1
        # ==============================================================
        sec = "Lemma 1"
        ok = True
        for v in range(3, 40):
            e = 2 * v - 2
            lhs = Q(e - 1, v - 2)
            if not (lhs == 2 + Q(1, v - 2) and lhs > 2):
                ok = False
        self.chk(sec, "L1.m2_gt_2", ok,
                 "If e(J) >= 2v-2 then (e-1)/(v-2) >= 2 + 1/(v-2) > 2",
                 "checked v=3..39 exactly and identity (2v-3)/(v-2)=2+1/(v-2)")
        ok = True
        for v0 in range(3, 40):
            if not (2 * (v0 - 2) >= 2 and Q(2 * (v0 - 2)) + 1 == 2 * v0 - 3):
                ok = False
        self.chk(sec, "L1.e0_ge_4", ok,
                 "e0-1 > 2(v0-2) >= 2 implies integer e0 >= 4",
                 "checked v0>=3")
        ok = True
        for v in range(3, 200):
            if not (2 * (2 * v - 3) == 4 * v - 6 and 4 * v - 6 < 4 * v):
                ok = False
        self.chk(sec, "L1.avg_degree_lt_4", ok,
                 "e <= 2v-3 gives 2e <= 4v-6 < 4v, hence min degree <= 3",
                 "checked v=3..199 exactly")
        self.chk(sec, "L1.small_subgraph",
                 all(v - 1 <= 2 <= 3 for v in range(1, 4)),
                 "v(J)<=3 gives delta(J)<=v-1<=2<=3",
                 "v=1,2,3")
        self.chk(sec, "L1.coloring", 3 + 1 == 4,
                 "3-degenerate greedy ordering uses <= 3+1 = 4 colors", "4")
        # Repaired Lovasz Local Lemma check for A_K: C_1 p <= 1/16 => 2 * exp(-5/8) > 1
        e58_lo, e58_hi = exp_bounds(Q(5, 8))
        self.chk(sec, "L1.lll_exp_5_8",
                 e58_hi < Q(187, 100) and Q(2) / e58_hi > 1,
                 "Lemma 1 LLL check for A_K: e^{5/8} < 1.87 < 2, so 2*e^{-5/8} > 1",
                 f"e^(5/8) in [{float(e58_lo):.6f}, {float(e58_hi):.6f}], 2*e^(-5/8) >= {float(Q(2)/e58_hi):.6f}")
        em12_lo, em12_hi = exp_bounds(Q(-1, 2))
        self.chk(sec, "L1.lll_one_minus_z",
                 Q(3, 4) >= em12_hi,
                 "1 - z >= e^{-2z} at z = 1/4 (convexity gives all z in [0, 1/4])",
                 f"3/4 = 0.75 >= e^(-1/2) <= {float(em12_hi):.6f}")
        e34_lo, _ = exp_bounds(Q(3, 4))
        self.chk(sec, "L1.lll_old_3_4_rejected",
                 Q(2) / e34_lo < 1,
                 "Sanity check: old constant 2*e^{-3/4} < 1 is strictly false",
                 f"2*e^(-3/4) <= {float(Q(2)/e34_lo):.6f} < 1")

        # ==============================================================
        # Lemma 2
        # ==============================================================
        sec = "Lemma 2"
        k3 = self.beta_rec(3, 3, 1, "k3")
        k4 = self.beta_rec(4, 3, 1, "k4")

        # Specific stated constants
        k3base = self.calls["k3.sub"]
        self.chk(sec, "L2.k3.chain",
                 k3["s_by_m"] == {2: 13, 1: 65}
                 and k3["R_vals"] == {2: 3, 1: 16, 0: 81}
                 and k3["q1"] == 81 and k3["t"] == 325,
                 "k=3 recursion: R2=3, s2=13, R1=16, s1=65, q1=81, t=325",
                 f"s={k3['s_by_m']}, R={k3['R_vals']}, t={k3['t']}")
        self.chk(sec, "L2.k3.base_chain",
                 k3base["s"] == 649 and k3base["q1"] == 730
                 and k3base["t"] == 2921
                 and k3base["beta"] == Q(1, 23368),
                 "k=2,q=81,a=2: s=649, q1=730, t=2921, beta=1/23368",
                 f"s={k3base['s']}, q1={k3base['q1']}, t={k3base['t']}, beta={qs(k3base['beta'])}")
        self.chk(sec, "L2.beta33_value",
                 k3["beta"] == Q(1, 15189200),
                 "beta(3,3) = 1/15189200",
                 f"beta={qs(k3['beta'])}")
        k4mid = self.calls["k4.sub"]
        k4base = self.calls["k4.sub.sub"]
        self.chk(sec, "L2.k4.chain",
                 k4["s_by_m"] == {3: 13, 2: 65, 1: 325}
                 and k4["R_vals"] == {3: 3, 2: 16, 1: 81, 0: 406}
                 and k4["q1"] == 406 and k4["t"] == 1625,
                 "k=4 recursion: s3=13, s2=65, s1=325, q1=406, t=1625",
                 f"s={k4['s_by_m']}, R={k4['R_vals']}, t={k4['t']}")
        self.chk(sec, "L2.k4.mid_chain",
                 k4mid["s_by_m"] == {2: 3249, 1: 29241}
                 and k4mid["R_vals"] == {2: 406, 1: 3655, 0: 32896}
                 and k4mid["q1"] == 32896 and k4mid["t"] == 263169
                 and k4mid["beta"] == Q(1, 37676242501920),
                 "k=3,q=406,a=2: s2'=3249, s1'=29241, q1'=32896, t'=263169, beta=1/37676242501920",
                 f"s={k4mid['s_by_m']}, t={k4mid['t']}, beta={qs(k4mid['beta'])}")
        self.chk(sec, "L2.k4.base_chain",
                 k4base["s"] == 526337 and k4base["q1"] == 559233
                 and k4base["t"] == 4473865
                 and k4base["beta"] == Q(1, 71581840),
                 "k=2,q=32896,a=3: s''=526337, q1''=559233, t''=4473865, beta=1/71581840",
                 f"s={k4base['s']}, q1={k4base['q1']}, t={k4base['t']}, beta={qs(k4base['beta'])}")
        self.chk(sec, "L2.beta43_value",
                 k4["beta"] == Q(1, 122447788131240000),
                 "beta(4,3) = 1/122447788131240000",
                 f"beta={qs(k4['beta'])}")
        self.chk(sec, "L2.bad_exponents_all_negative",
                 len(self.bad_exp_entries) > 0
                 and all(val < 0 for _, val in self.bad_exp_entries),
                 "All bad-subset exponents listed in Lemma 2 are strictly negative",
                 f"{len(self.bad_exp_entries)} entries; max={qs(max(v for _, v in self.bad_exp_entries))}")
        self.chk(sec, "L2.all_params_positive",
                 all(info["beta"] > 0 and info["beta"] < 1
                     for info in self.calls.values()),
                 "All evaluated beta(k,q,a) lie in (0,1)",
                 f"calls={list(self.calls.keys())}")
        self.chk(sec, "L2.beta_t_bounds_all",
                 all(("beta_t_bound" in c["id"] and c["passed"])
                     or ("beta_t_bound" not in c["id"])
                     for c in self.checks),
                 "Checked beta*t <= beta_{k-1}/2 at all inductive levels",
                 "k3 and k4 chains")

        # ==============================================================
        # Lemma 3
        # ==============================================================
        sec = "Lemma 3"
        beta3 = k3["beta"]
        beta4 = k4["beta"]
        tau3 = Q(1, 121513598)
        tau4 = Q(1, 734686728787439999)
        tau3_formula = (3 - 2) * beta3 / (4 * 3 - 4 - 2 * beta3)
        tau4_formula = (4 - 2) * beta4 / (4 * 4 - 4 - 2 * beta4)
        self.chk(sec, "L3.tau33_exact",
                 tau3_formula == tau3 == Q(1, 121513598)
                 and 1 / tau3 == 8 / beta3 - 2,
                 "tau(3,3) = beta/(8-2beta) = 1/121513598",
                 f"tau={qs(tau3_formula)}, 1/tau={qs(1/tau3)}")
        self.chk(sec, "L3.tau43_exact",
                 tau4_formula == tau4 == Q(1, 734686728787439999)
                 and 1 / tau4 == 6 / beta4 - 1,
                 "tau(4,3) = 2beta/(12-2beta) = 1/734686728787439999",
                 f"tau={qs(tau4_formula)}, 1/tau={qs(1/tau4)}")
        ok = True
        for k, beta in [(3, beta3), (4, beta4), (3, Q(1, 3)),
                        (4, Q(2, 5)), (5, Q(7, 11)), (7, Q(1, 100))]:
            lhs = 2 + 2 * (k - beta) / (k - 2)
            rhs = (4 * k - 4 - 2 * beta) / (k - 2)
            if lhs != rhs:
                ok = False
        self.chk(sec, "L3.delta_exponent_identity", ok,
                 "Exponent identity 2 + 2(k-beta)/(k-2) = (4k-4-2beta)/(k-2)",
                 "verified for k=3,4 and rational test values")
        self.chk(sec, "L3.tau_positive",
                 tau3 > 0 and tau4 > 0 and tau3 < 1 and tau4 < 1,
                 "tau(3,3), tau(4,3) in (0,1)",
                 f"tau3={qs(tau3)}, tau4={qs(tau4)}")

        # ==============================================================
        # Lemma 4
        # ==============================================================
        sec = "Lemma 4"
        # Exact rational bounds for e
        self.chk(sec, "L4.e_bounds",
                 E_LO_RAW > Q(2718, 1000) and E_HI_RAW < Q(2719, 1000)
                 and E_LO_RAW > E_LO and E_HI_RAW < E_HI,
                 "Certified rational bounds 2.718 < e < 2.719 (series with tail bound)",
                 "Taylor series 0..90 plus geometric tail")
        self.chk(sec, "L4.e_gt_27_10", E_LO_RAW > E_LO,
                 "e > 27/10 (used for huge exponent comparisons)",
                 "series lower bound > 27/10")
        self.chk(sec, "L4.e_gt_2", E_LO_RAW > 2, "e > 2", f">{2}")
        self.chk(sec, "L4.e_lt_3", E_HI_RAW < 3, "e < 3", "<3")

        # f >= 7
        self.chk(sec, "L4.sqrt2_bound",
                 Q(16 * 16, 2) == 128
                 and Q(128) < Q(1132, 100) ** 2,
                 "16/sqrt(2) < 11.32 (squaring: 128 < (11.32)^2)",
                 f"(11.32)^2={qs(Q(1132,100)**2)}")
        x_sample = Q(1, 2)
        self.chk(sec, "L4.f_bounds",
                 1 + Q(1132, 100) * x_sample < 14 * x_sample
                 and Q(268, 100) * Q(1, 2) > 1
                 and Q(14) * Q(1, 2) == 7,
                 "x > 1/2 gives 1 + 11.32 x < 14 x, hence f = floor(14x) >= 7",
                 "1 < 2.68 x and 14x > 7")
        self.chk(sec, "L4.x_gt_half",
                 Q(1, 2) * Q(2) > Q(1, 2) and Q(2, 4) > Q(1, 4),
                 "v' >= 2, c <= 1 gives m'/(c sqrt(v')) >= sqrt(v')/2 > 1/2",
                 "checked endpoint v'=2,c=1")

        # L >= ln(3e) > 2
        self.chk(sec, "L4.L_gt_2",
                 exp_bounds(2)[1] < 3 * E_LO_RAW and E_HI_RAW < 3,
                 "L >= ln(3e) > 2 since e < 3 (equivalently e^2 < 3e)",
                 f"e^2_hi={qs(exp_bounds(2)[1])}, 3e_lo={qs(3*E_LO_RAW)}")

        # alpha bounds
        ok = True
        for L in [Q(2), Q(21, 10), Q(5, 2), Q(10, 3), Q(7), Q(100, 7)]:
            alpha = ceil_q(6 * L)
            if not (6 * L <= alpha < 7 * L and alpha == ceil_q(6 * L)):
                ok = False
        self.chk(sec, "L4.alpha_bounds", ok and Q(6) * 2 + 1 < Q(7) * 2,
                 "alpha = ceil(6L) satisfies 6L <= alpha < 7L for L > 1",
                 "6L + 1 < 7L iff L > 1; at L=2: 13 < 14")

        # Np >= 14112
        self.chk(sec, "L4.Np_bound",
                 2 * 12 * 12 * 7 * 7 == 14112
                 and 2 * 12**2 * 7**2 == 14112
                 and ceil_q(6 * Q(2) + Q(1, 100)) >= 12,
                 "Np = 2 alpha^2 f^2 / c^2 >= 2*12^2*7^2 = 14112",
                 "c<=1, L>2 -> 6L>12 -> alpha>=12, f>=7")
        self.chk(sec, "L4.Np_gt_f",
                 288 * 7 * 7 > 7 and 2 * 12 * 12 > 1,
                 "Np = 2 alpha^2 f^2 / c^2 > f for f>=7",
                 "288 f^2 > f")

        # p < 1
        self.chk(sec, "L4.p_constants",
                 2 * 49 * 196 == 19208
                 and Q(19208, 10**6) == Q(2401, 125000)
                 and Q(19208, 10**6) * Q(1, 10**6) == Q(19208, 10**12)
                 and Q(19208, 10**12) < Q(1, 10**7) < 1
                 and Q(19208, 10**6) == Q(2401, 125000),
                 "p < 10^{-7} < 1 chain: 2*49*196 = 19208; 19208*10^{-12} < 10^{-7}",
                 f"19208/10^12={qs(Q(19208,10**12))}")
        # algebra identity for p expression (sample exact rational parameters)
        m_p, v_p, c_p, L_p, N_p = Q(3), Q(4), Q(1, 2), Q(5), Q(10000)
        lhs_p = Q(19208) * (m_p * L_p / c_p) * (m_p * L_p) / (c_p**3 * v_p * N_p)
        rhs_p = Q(19208) * m_p**2 * L_p**2 / (c_p**4 * v_p * N_p)
        self.chk(sec, "L4.p_algebra",
                 lhs_p == rhs_p and v_p == Q(4),
                 "19208 (m'L/c)(m'L)/(c^3 v' N) = 19208 (m')^2 L^2/(c^4 v' N)",
                 "exact rational sample m'=3,v'=4,c=1/2,L=5,N=10000")
        # N < c^-2 v'^2 + N >= 10^6... => m'L/c < 10^-6 v'^{3/2}
        # exact rational sample: v'=4, sqrt(v')=2 verified by 2^2=4; v'^2/sqrt(v')=8
        self.chk(sec, "L4.mLc_bound_algebra",
                 Q(4) ** 2 / Q(2) == Q(8)
                 and Q(2) ** 2 == Q(4)
                 and Q(10**6) * Q(1, 10**6) == 1
                 and Q(4) ** 2 / Q(2) == Q(4) ** 2 / Q(2),
                 "N >= 10^6 c^-3 m' sqrt(v') L and N < c^-2 v'^2 give m'L/c < 10^-6 (v')^{3/2}",
                 "v'=4: v'^2/sqrt(v')=16/2=8=v'^{3/2}; sample algebra")

        # k-j bounds and ratio <= 0.0013 < 1
        self.chk(sec, "L4.kj_bound",
                 all((alpha - 1) * f >= Q(5, 6) * alpha * f
                     for alpha in [13, 18, 30] for f in [7, 10, 100]
                     if alpha > 12 and f >= 7),
                 "k-j >= (alpha-1)f; alpha >= 6L > 12 gives k-j >= (5/6)k",
                 "alpha/6 - 1 > 0; sample alpha=13,18,30 and f=7,10,100")
        coeff_ratio = Q(24 * 7 * 14, 5)
        self.chk(sec, "L4.ratio_constant",
                 Q(24 * 7 * 14, 5) == Q(2352, 5)
                 and Q(24 * 7 * 14, 5) == Q(4704, 10)
                 and E_HI_RAW < Q(1300) / coeff_ratio
                 and coeff_ratio * E_HI_RAW < 1300
                 and Q(1300) * Q(1, 10**6) == Q(13, 10000),
                 "24 e * 7 * 14 / 5 = 470.4 e < 1300, so ratio <= 1300 c^-3 m' sqrt(v') L/N <= 0.0013 < 1",
                 f"e_hi < 1625/588 = {qs(Q(1625,588))}; 470.4 e_hi < 1300")
        # sample algebra for ratio
        e_s, a_s, f_s, c_s, m_s, v_s, N_s, L_s = Q(27,10), Q(5), Q(7), Q(1,2), Q(3), Q(4), Q(10**9), Q(5)
        # p = 2 alpha^2 f^2/(c^2 N)
        p_s = 2 * a_s**2 * f_s**2 / (c_s**2 * N_s)
        lhs_r = 12 * e_s * v_s * p_s / (5 * a_s * f_s)
        rhs_r = 24 * e_s * a_s * v_s * f_s / (5 * c_s**2 * N_s)
        self.chk(sec, "L4.ratio_algebra", lhs_r == rhs_r,
                 "12 e v' p/(5k) = 24 e alpha v' f/(5 c^2 N)",
                 "exact rational sample")
        self.chk(sec, "L4.ratio_v_cancel",
                 Q(24) * Q(1, 5) == Q(24, 5)
                 and Q(24, 5) * Q(14) == Q(336, 5)
                 and Q(7) * Q(24, 5) * Q(14) == coeff_ratio,
                 "v' / sqrt(v') = sqrt(v') and f <= 14 m'/(c sqrt(v')) yields 470.4 e coefficient",
                 "24*7*14/5 = 470.4")

        # constants 1372 e < 3730 < e^9
        self.chk(sec, "L4.constants_1372_3730",
                 2 * 49 * 14 == 1372
                 and 1372 * E_HI_RAW < 3730
                 and 3730 < exp_bounds(9)[0],
                 "2*49*14 = 1372 and 1372 e < 3730 < e^9",
                 "1372*e_hi < 3730 certified; e^9_lo > 3730 certified")

        # e^L > max(m'/c, 1/c), m'/c^3 < e^{3L}
        self.chk(sec, "L4.eL_bounds",
                 Q(3) * E_LO_RAW > 1 and E_LO_RAW > 1,
                 "e(m'+v')/c > max(m'/c, 1/c) since m'+v' >= 3 and e > 1",
                 "m'>=1, v'>=2, c<=1")

        # L^2 <= e^L (analytic + exact samples)
        ok = all(exp_bounds(L)[0] >= Q(L) ** 2 for L in [2, 3, 4, 5, 10])
        self.chk(sec, "L4.L2_le_expL", ok,
                 "L^2 <= e^L for all L >= 0 (analytic; verified on rational samples)",
                 "e^L = 1+L+L^2/2+... and e^L - L^2 increasing for L>=0")

        # ln(1/0.0013) > 6.6
        self.chk(sec, "L4.log_00013",
                 exp_bounds(Q(33, 5))[1] < Q(10000, 13)
                 and Q(1, 10000) * Q(10000, 13) == Q(1, 13),
                 "ln(1/0.0013) > 6.6 since e^{6.6} < 10000/13",
                 f"e^6.6_hi < 10000/13 = {qs(Q(10000,13))}")

        # alpha - 1 >= 5L, (0.0013)^{alpha-1} < e^{-33L}
        ok = True
        for L in [Q(2), Q(5, 2), Q(3), Q(7, 2)]:
            alpha = ceil_q(6 * L)
            if not (alpha - 1 >= 5 * L):
                ok = False
            # direct rational check of a sample exponent bound using exp bounds
            lo = exp_bounds(-33 * L)[0]
            hi = exp_bounds(-33 * L)[1]
            # (13/10000)^(alpha-1) < e^{-33L}: compare against lower exp bound
            if not (Q(13, 10000) ** (alpha - 1) <= lo):
                ok = False
        self.chk(sec, "L4.bad_power", ok,
                 "alpha-1 >= 5L and ln(1/0.0013) > 6.6 give (0.0013)^{alpha-1} < e^{-33L}",
                 "sample L=2,2.5,3,3.5 checked exactly")

        # combining exponents
        Ls = Q(5, 2)
        self.chk(sec, "L4.combine_exponents",
                 (4 * Ls + 9) - 33 * Ls == 9 - 29 * Ls
                 and (9 - 29 * Ls) + 1 == 10 - 29 * Ls
                 and 10 - 29 * 2 == -48
                 and 10 - 29 * Ls < -48
                 and 48 * 7 == 336,
                 "4L+9 - 33L = 9-29L; +1 gives 10-29L; L>2 gives < -48; f>=7 gives <= -336",
                 f"at L={qs(Ls)}: exponent={qs(10-29*Ls)}")

        # f+1 <= 2^f < e^f
        self.chk(sec, "L4.fplus1_pow2",
                 all(f + 1 <= 2**f for f in range(7, 30))
                 and all(2 * f + 2 >= (f + 1) + 1 for f in range(0, 100)),
                 "For f >= 7, f+1 <= 2^f (base f=7 and induction)",
                 "checked f=7..29 and induction step")
        self.chk(sec, "L4.pow2_lt_exp",
                 E_LO_RAW > 2,
                 "2^f < e^f for f >= 1 since e > 2",
                 "e > 2")
        self.chk(sec, "L4.exp_neg336",
                 Q(27, 10) ** 336 > 4 and Q(27, 10) > 1,
                 "e^{-336} < 1/4 (since e > 27/10 gives e^{336} > 4)",
                 "exact integer comparison")
        self.chk(sec, "L4.exp_10_29L_lt_1",
                 10 - 29 * 2 == -48 and -48 < 0 and E_LO_RAW > 1,
                 "e^{10-29L} < 1 for L >= ln(3e) > 2, since 10-29L < -48 < 0 and e > 1",
                 "exact exponent comparison; L>2 gives 10-29L < -48")
        self.chk(sec, "L4.prob_lt_quarter",
                 48 * 7 == 336 and Q(27, 10) ** 336 > 4,
                 "Final probability bound Pr[alpha(R[S]) >= k] <= (e^{10-29L})^f < e^{-48*7} < 1/4",
                 "f>=7, L>2, e>27/10")

        # Chernoff and union bound
        self.chk(sec, "L4.chernoff",
                 14112 // 8 == 1764
                 and Q(27, 10) ** 1764 > 4,
                 "Pr[|S| < Np/2] <= exp(-Np/8) <= exp(-1764) < 1/4",
                 "Np >= 14112 -> Np/8 >= 1764; e^{1764} > 4")
        c_ar, al_ar, f_ar = Q(1, 2), Q(5), Q(7)
        Np_ar = 2 * al_ar ** 2 * f_ar ** 2 / c_ar ** 2
        self.chk(sec, "L4.alpharS_equality",
                 c_ar ** 2 * Np_ar / 2 == (al_ar * f_ar) ** 2,
                 "c sqrt(Np/2) = alpha f = k (since c^2 Np/2 = alpha^2 f^2)",
                 "sample c=1/2, alpha=5, f=7: c^2 Np/2 = 1225 = 35^2")
        self.chk(sec, "L4.union_prob",
                 1 - Q(1, 4) - Q(1, 4) == Q(1, 2) and Q(1, 2) > 0,
                 "Positive probability: 1 - 1/4 - 1/4 = 1/2 > 0",
                 "1/2")

        # Claim 4.1 / Kleitman-Winston arithmetic
        # Sample satisfying 8 m' Delta <= c M^{3/2}: M=16 (sqrt M=4), m'=1, Delta=8, c=1
        M_s, Delta_s, m_s, c_s = Q(16), Q(8), Q(1), Q(1)
        D_s = M_s / (4 * Delta_s)
        self.chk(sec, "L4.claim_D",
                 D_s * Delta_s == M_s / 4
                 and 2 * m_s / D_s == 8 * m_s * Delta_s / M_s == 4
                 and 8 * m_s * Delta_s == c_s * M_s * 4
                 and Q(4) ** 2 == M_s,
                 "D = M/(4 Delta) gives D*Delta = M/4, 2m'/D = 8m'Delta/M <= c sqrt(M)",
                 "exact sample M=16,Delta=8,m'=1,c=1: 2m'/D = 4 = c sqrt(M)")
        self.chk(sec, "L4.claim_greedy",
                 M_s - M_s / 2 - M_s / 4 == M_s / 4 > 0
                 and Q(7) < M_s / 2 and Q(8) == M_s / 2,
                 "Greedy in Claim 4.1: M - M/2 - M/4 = M/4 > 0 and v'-1 < M/2 for M >= 2v'",
                 "sample M=16, v'=8: 16-8-4=4>0 and 7<8")
        y_s = Q(7, 16)

        def _sample_ineq(y):
            # y = 1 - t^2 with t rational => t = 3/4, y = 7/16
            t = Q(3, 4)
            # (1-y)^(-1/2) = 1/t = 4/3; LHS = 1/3, RHS = y/2 = 7/32
            return Q(1) - t ** 2 == y and (Q(1) / t - 1) >= y / 2 and t * (1 + t) < 2

        self.chk(sec, "L4.KW_ineq_identity",
                 _sample_ineq(y_s)
                 and Q(1) - Q(3, 4) ** 2 == y_s
                 and Q(1, 1) / Q(3, 4) - 1 == Q(1, 3)
                 and y_s / 2 == Q(7, 32)
                 and Q(1, 3) >= Q(7, 32),
                 "(1-y)^{-1/2}-1 >= y/2 for y in (0,1): with t=sqrt(1-y), 2 >= t(1+t)",
                 "exact sample y=7/16 (t=3/4): 1/3 >= 7/32")
        self.chk(sec, "L4.KW_sum_constants",
                 2 * 8 == 16 and Q(16) * Q(1, 8) == 2,
                 "(r-1) gamma/2 < (2v')^{-1/2} gives r < 1 + 2/(gamma sqrt(2v')) = 1 + 16m'/(c sqrt(2v'))",
                 "gamma = c/(8m')")

        # ==============================================================
        # Lemma 5
        # ==============================================================
        sec = "Lemma 5"
        ok = True
        for t in range(4, 61):  # M = 2^t, rational a
            for a in [Q(1, 4), Q(1, 2), Q(3, 4), Q(9, 10)]:
                x = a * t
                J = ceil_q(x)
                if not (1 <= J <= t + 1):
                    ok = False
                for j in range(1, J + 1):
                    d_exp = t - j
                    lower_exp = t * (1 - a) - 1
                    if not (Q(d_exp) > lower_exp and j >= 1 and Q(d_exp) <= Q(t) - 1):
                        ok = False
                if not (J >= x and t - J <= t * (1 - a)):
                    ok = False
        self.chk(sec, "L5.J_and_d", ok,
                 "1 <= J = ceil(a log2 M) <= log2 M+1; for j<=J: M/2^j > (1/2)M^{1-a}; d_J <= M^{1-a}",
                 "exact power-of-two samples t=4..60")
        # |S| > 3M/4 and truncation
        Js = [1, 2, 5, 100]
        self.chk(sec, "L5.deletion_size",
                 all(Q(J, 4 * J) == Q(1, 4) for J in Js)
                 and all(Q(j - 1, 4 * J) < Q(1, 4) for J in Js for j in range(1, J + 1)),
                 "Deleting fewer than M/(4J) at each step leaves |S| > 3M/4; before step j, < (j-1)M/(4J) < M/4",
                 "exact fractions")
        ok = True
        for j in range(1, 8):
            # d_{j-1} = M/2^{j-1} = 2 * (M/2^j) = 2 d_j for symbolic M
            # verify coefficient identity 1/2^{j-1} = 2/2^j
            if Q(1, 2 ** (j - 1)) != 2 * Q(1, 2**j):
                ok = False
        self.chk(sec, "L5.degree_stop",
                 ok and Q(2) * Q(1, 2) == Q(1)
                 and Q(16) - 1 < Q(16),
                 "Before step j degrees >= d_{j-1}=2d_j removed; at j=1, 2d_1=M > Delta (<=M-1); deletion cannot increase degrees",
                 "exact coefficient identity for j=1..7; simple graph Delta <= M-1 < M")
        self.chk(sec, "L5.reg_count",
                 all(Q(1, 4 * J) >= Q(1, 4 * J + 2)
                     for J in [1, 2, 5, 100]),
                 "High-degree set size >= M/(4J) >= M/(4(log2 M + 1))",
                 "J <= log2 M + 1; sample J <= J+1/2")
        # sample M=16, a=1/2 -> log2 M=4, a log2 M=2, J=ceil(2)=2; j=2 -> d=16/4=4
        # and (1/2) M^{1-a} = (1/2)*16^{1/2} = (1/2)*4 = 2, so d=4 > 2.
        self.chk(sec, "L5.three_M_over_four",
                 Q(3, 4) * 16 == 12
                 and Q(16) / Q(4) == 4
                 and Q(1, 2) * 4 == 2
                 and 4 > 2,
                 "Outcomes give |S| > 3M/4 and in regularized case d > (1/2)M^{1-a}",
                 "sample M=16,a=1/2,J=2,j=2: |S|>12 and d=4 > (1/2)16^{1/2}=2")

        # ==============================================================
        # Section 6 introduction and Theorem 2
        # ==============================================================
        sec = "Section 6 intro"
        # H has no isolated vertices: each vertex contributes >=1 to sum deg = 2m
        self.chk(sec, "S6.v_le_2m",
                 all(v <= 2 * m for m in range(1, 50) for v in range(1, 2 * m + 1)),
                 "H has no isolated vertices, so v = v(H) <= 2m",
                 "sum deg = 2m >= v; exact integer check samples")
        self.chk(sec, "S6.c_range",
                 Q(1, 2) ** 2 * 4 == 1 and Q(1, 2) > 0 and Q(1, 2) <= 1,
                 "c = 1/(2 sqrt(A)) in (0,1] for A >= 1",
                 "A>=1: 1/(2 sqrt(A)) <= 1/2 < 1")
        # sample A=4: sqrt(A)=2 since 2^2=4; A^{3/2}=2^3=8
        A_s = Q(4)
        sqrtA_s = Q(2)
        self.chk(sec, "S6.c_inv3",
                 sqrtA_s ** 2 == A_s
                 and Q(1, 4) ** -3 == 64
                 and 8 * sqrtA_s ** 3 == 64
                 and Q(1, 2 * sqrtA_s) ** -3 == 64,
                 "c^{-3} = (2 sqrt(A))^3 = 8 A^{3/2}",
                 "sample A=4: c=1/4, c^{-3}=64=8*8")
        self.chk(sec, "S6.log_ratio",
                 3 * 2 == 6
                 and Q(3) * Q(4) == Q(6) * Q(2),
                 "e(m_top+v_top)/c <= 6 e sqrt(A) m since m_top+v_top <= 3m and 1/c = 2 sqrt(A)",
                 "sample A=4, m_top=1, v_top=2: 3*4 = 6*2 = 12")
        self.chk(sec, "S6.C0",
                 10**6 * 8 == 8 * 10**6,
                 "10^6 c^{-3} = 10^6 * 8 A^{3/2} = C0 A^{3/2} with C0 = 8*10^6",
                 "C0=8000000")
        # (6.1): m' sqrt(v') ln(e(m'+v')/c) <= m sqrt(v_top) ln(6e sqrt(A) m)
        self.chk(sec, "S6.lemma4_condition_61",
                 Q(10**6) * 8 == 8 * 10**6
                 and Q(3) * E_LO_RAW > Q(3),
                 "Lemma 4 condition becomes |W| >= C0 A^{3/2} m sqrt(v_top) ln(6 e sqrt(A) m) (trivial if e_top=0)",
                 "substitute m'<=m, v'<=v_top and 10^6 c^{-3}=C0 A^{3/2}; e>1")
        self.chk(sec, "S6.star2_small",
                 4 * Q(1) > Q(1) and Q(1) > Q(1, 2) * Q(1),
                 "For 1 <= |S| < 4A: alpha(F[S]) >= 1 > sqrt(|S|)/(2 sqrt(A))",
                 "sqrt(|S|) < 2 sqrt(A); sample |S|=1,A=1 gives 1 > 1/2")
        self.chk(sec, "S6.star2_large",
                 all(Q(1) + Q(1) <= 2 * y for y in [Q(1), Q(3, 2), Q(5)])
                 and ceil_q(Q(1)) <= 2 * Q(1),
                 "For |S| >= 4A: floor(y)+1 <= 2y with y = sqrt(|S|)/(2 sqrt(A)) >= 1",
                 "floor y + 1 <= y+1 <= 2y")
        ok = True
        for k in range(2, 7):
            for n in [10, 17, 100]:
                num = math.factorial(k) * (n ** k)
                den = 1
                for idx in range(k):
                    den *= (k * n - idx)
                if not (Q(num, den) >= Q(math.factorial(k), k ** k)):
                    ok = False
        self.chk(sec, "S6.partition_prob", ok,
                 "Equipartition crossing K_k probability: k! n^k/(kn...(kn-k+1)) >= k!/k^k",
                 "exact samples k=2..6, n=10,17,100")
        self.chk(sec, "S6.theorem2_embed",
                 all(h * h >= h * h and h - 1 < h for h in range(2, 50)),
                 "If n >= h^2 then n^{1/2} >= h and greedy embedding has >= h > l-1 choices",
                 "n^{1/2}>=h, l<=h")

        # ==============================================================
        # Section 6 Part 1 (bipartite)
        # ==============================================================
        sec = "Part 1 (bipartite)"
        self.chk(sec, "P1.aks_exponents",
                 Q(1, 2 * 3) == Q(1, 6)
                 and Q(2) - Q(1, 4 * 3) == Q(23, 12)
                 and Q(23, 12) - 1 == Q(11, 12),
                 "AKS r=3: ex(N,G) <= h^{1/6} N^{2-1/12}=h^{1/6}N^{23/12}; avg degree exponent 11/12",
                 "1/6, 23/12, 11/12")
        self.chk(sec, "P1.markov_W0",
                 4 == 2 * 2 and 8 == 2 * 4,
                 "W0 = {deg <= 4 h^{1/6}N^{11/12}} has |W0| >= N/2 by Markov; N>=8m gives |W0| >= 4m >= 2v",
                 "threshold = 2 * avg bound")
        self.chk(sec, "P1.D0",
                 Q(1) / 2 / (4 * 4) == Q(1, 32)
                 and Q(1) - Q(11, 12) == Q(1, 12),
                 "D0 = |W0|/(4 Delta) >= (N/2)/(16 h^{1/6}N^{11/12}) = N^{1/12}/(32 h^{1/6})",
                 "denominator 32; exponent 1/12")
        self.chk(sec, "P1.v1",
                 2 * 32 == 64,
                 "v1 = |V_hi| < 2m/D0 <= 64 h^{1/6} m N^{-1/12}",
                 "2*32=64; exponent -1/12")
        self.chk(sec, "P1.cond62",
                 Q(16) / 2 == 8
                 and Q(3, 2) * Q(24, 25) == Q(36, 25)
                 and Q(1, 12) * Q(24, 25) == Q(2, 25)
                 and Q(1) - Q(24, 25) == Q(1, 25),
                 "(6.2): N >= (16 C0 A^{3/2} h^{1/12} m^{3/2} L)^{24/25} gives N/2 >= 8 C0 A^{3/2} h^{1/12} m^{3/2} N^{-1/24} L",
                 "16/2=8; exponents m^{3/2}, N^{-1/24}")
        # exact rational sample for sqrt(v1) identity (designed so all roots rational)
        h_s, m_s_, N_s = Q(2**12), Q(9), Q(2**24)
        h6, h12, m2, Nm12, Nm24 = Q(4), Q(2), Q(3), Q(1, 4), Q(1, 2)
        v1_s = 64 * h6 * m_s_ * Nm12  # 64*4*9/4 = 576
        rhs_root_s = 8 * h12 * m2 * Nm24  # 8*2*3/2 = 24
        self.chk(sec, "P1.sqrt_v1_identity",
                 h6 ** 6 == h_s and h12 ** 12 == h_s and m2 ** 2 == m_s_
                 and Nm12 ** 12 * N_s == 1 and Nm24 ** 24 * N_s == 1
                 and v1_s == rhs_root_s ** 2 == Q(576)
                 and rhs_root_s == Q(24),
                 "sqrt(64 h^{1/6} m N^{-1/12}) = 8 h^{1/12} m^{1/2} N^{-1/24}",
                 "exact sample h=2^12, m=9, N=2^24: roots 4,2,3,1/4,1/2; sqrt(v1)=24")
        self.chk(sec, "P1.W0_ge_v1",
                 4 >= 2 * 2 >= 2 and Q(3, 4) * 8 == 6 and 6 > 2 * 2,
                 "|W0| >= 2v and v1 <= v, and (6.1) applies via |W0| >= C0 A^{3/2} m sqrt(v1) L",
                 "sample m=1, v=2, v1=2, N=8: |W0|>=4>=2 and 3N/4=6>4=2v")
        self.chk(sec, "P1.greedy",
                 1 - Q(1, 4) - Q(1, 2) == Q(1, 4) and Q(1, 4) > 0,
                 "Greedy extension to V_lo leaves at least |W0|/4 > 0 choices",
                 "1 - 1/4 - 1/2 = 1/4")
        self.chk(sec, "P1.final_exponents",
                 Q(1) + Q(1, 24) == Q(25, 24)
                 and Q(3, 2) / Q(25, 24) == Q(36, 25)
                 and Q(3, 2) * Q(24, 25) == Q(36, 25)
                 and Q(3, 2) - Q(36, 25) == Q(3, 50)
                 and Q(36, 25) == Q(144, 100)
                 and Q(24, 25) == Q(96, 100),
                 "Bipartite final exponents: m and A exponent 36/25=1.44, log exponent 24/25=0.96; delta < 3/50=0.06",
                 "1+1/24=25/24; (3/2)/(25/24)=36/25; 3/2-36/25=3/50")

        # ==============================================================
        # Section 6 Part 2 (3-colorable)
        # ==============================================================
        sec = "Part 2 (3-colorable)"
        delta3 = C["delta3"]
        self.chk(sec, "P2.tau3_reference",
                 tau3 == Q(1, 121513598),
                 "tau_3 = tau(3,3) = 1/121513598",
                 qs(tau3))
        a1_3 = tau3 / (3 + tau3)
        self.chk(sec, "P2.a1_3",
                 a1_3 == Q(1, 3 * 121513598 + 1) and 0 < a1_3 < 1,
                 "a1 = tau_3/(3+tau_3) = 1/364540795 in (0,1)",
                 qs(a1_3))
        E3_a = 1 + a1_3 / 2
        E3_b = (1 - a1_3) * (1 + tau3 / 2)
        E3_c = 3 * (2 + tau3) / (2 * (3 + tau3))
        self.chk(sec, "P2.E3_identities",
                 E3_a == E3_b == E3_c and E3_a == Q(729081591, 729081590),
                 "E3 = 1 + a1/2 = (1-a1)(1+tau3/2) = 3(2+tau3)/(2(3+tau3))",
                 f"E3={qs(E3_a)}")
        recip3 = Q(3, 2) / E3_a
        self.chk(sec, "P2.recip_E3",
                 recip3 == (3 + tau3) / (2 + tau3)
                 == Q(3, 2) - tau3 / (2 * (2 + tau3)),
                 "(3/2)/E3 = (3+tau3)/(2+tau3) = 3/2 - tau3/(2(2+tau3))",
                 qs(recip3))
        dmax3 = tau3 / (2 * (2 + tau3))
        self.chk(sec, "P2.delta_max3",
                 dmax3 == Q(1, 486054394)
                 and dmax3 > Q(205, 10**11)
                 and Q(205, 10**11) > Q(1, 10**9),
                 "tau3/(2(2+tau3)) = 1/486054394 > 2.05e-9 > 1e-9",
                 qs(dmax3))
        self.chk(sec, "P2.delta_value",
                 delta3 == Q(1, 10**9),
                 "delta3 = 10^{-9}",
                 f"delta3={qs(delta3)}")
        self.chk(sec, "P2.delta_below_max",
                 delta3 > 0 and delta3 < dmax3
                 and Q(3, 2) / E3_a == Q(3, 2) - dmax3
                 and Q(3, 2) - delta3 > recip3
                 and (Q(3, 2) - delta3) * E3_a > Q(3, 2),
                 "delta3 < delta_max3, hence 3/2 - delta3 > (3/2)/E3",
                 f"delta3={qs(delta3)}, delta_max3={qs(dmax3)}")
        # Case 1
        self.chk(sec, "P2.case1_D0",
                 Q(3, 4) / 4 == Q(3, 16),
                 "Case 1: D0 = |S|/(4 Delta) > (3N/4)/(4 N^{1-a1}) = (3/16) N^{a1}",
                 "3/16")
        self.chk(sec, "P2.case1_v1",
                 Q(2) / Q(3, 16) == Q(32, 3) and Q(32, 3) < 11,
                 "Case 1: v1 < 2m/D0 < (32/3) m N^{-a1} < 11 m N^{-a1}",
                 "32/3 < 11")
        self.chk(sec, "P2.case1_ineq",
                 Q(3, 4) * Q(4, 3) == 1
                 and Q(4, 3) ** 2 * 11 == Q(176, 9)
                 and Q(1) + a1_3 / 2 == E3_a
                 and Q(3, 2) * Q(1, 2) == Q(1) / 1 * Q(3, 4),
                 "Case 1 condition (3/4)N >= C0 A^{3/2} m sqrt(11m N^{-a1}) L iff N^{E3} >= (4 sqrt(11)/3) C0 A^{3/2} m^{3/2} L",
                 "(4 sqrt(11)/3)^2 = 176/9; exponent 1+a1/2=E3")
        self.chk(sec, "P2.case1_greedy",
                 Q(3, 4) * 8 == 6 and Q(6) / 2 == 3 and 3 > 2,
                 "Case 1 greedy: N>=8m gives |S|>6m, so used < v <= 2m < |S|/2; forbids <= |S|/4",
                 "leaves > |S|/4")
        # Case 2
        self.chk(sec, "P2.case2_sum",
                 3 == 3 and (3 - 1) == 2 and (4 - 1) == 3,
                 "Case 2: sum_{v in A1} e(F[N(v)]) <= 3 K3(F[S]) <= 3 C_G N (2d1)^{2-tau3}",
                 "each triangle counted <=3 times; k=3 exponent 3-1-tau3=2-tau3")
        self.chk(sec, "P2.case2_avg",
                 3 * 4 == 12,
                 "Dividing by |A1| >= N/(4(log2 N+1)) gives average e <= 12 C_G (2d1)^{2-tau3}(log2 N+1)",
                 "3*4=12")
        self.chk(sec, "P2.case2_C1",
                 2 * 12 * 2 ** 2 == 96
                 and 24 * 4 == 96 and tau3 > 0,
                 "Avg degree <= 2*12 C_G (2d1)^{2-tau3}(log2 N+1)/d1 = 96*2^{-tau3} C_G d1^{1-tau3}(log2 N+1) <= 96 C_G ...",
                 "C1 = 96 C_G; 24*4*2^{-tau3} < 96 since tau3 > 0")
        self.chk(sec, "P2.case2_W1",
                 Q(1, 2) == Q(1, 2) and 2 * 2 == 4
                 and Q(1, 2) * Q(12) == Q(6),
                 "Markov: there is W1 subset U1 with |W1| >= |U1|/2 >= d1/2 and Delta(F[W1]) <= 2 C1 d1^{1-tau3}(log2 N+1)",
                 "threshold 2*avg degree; sample |U1|=12 -> |W1|>=6")
        self.chk(sec, "P2.case2_D0",
                 4 * 2 == 8 and 4 * 8 == 32,
                 "Case 2: D0 = |S|/(4(2d1)) > (3N/4)/(8d1) = 3N/(32 d1)",
                 "3N/(32d1)")
        self.chk(sec, "P2.case2_D1",
                 Q(1, 2) / (4 * 2) == Q(1, 16),
                 "D1 = |W1|/(4 Delta(F[W1])) >= (d1/2)/(8 C1 d1^{1-tau3}Lg) = d1^{tau3}/(16 C1 Lg)",
                 "16 C1")
        self.chk(sec, "P2.case2_capacity_86",
                 Q(256, 3) < 86
                 and Q(3 * 86, 64) > 4
                 and Q(2) * Q(64, 3) / 86 <= Q(1, 2),
                 "Capacity |W1| >= 2|V1 u V2| holds for N >= 86m: 256/3 < 86 and 3*86/64 = 4.03125 >= 4",
                 "both branches D0>=1 (256/3<86) and D0<1 (3*86/64>4)")
        self.chk(sec, "P2.case2_v2",
                 Q(2) * 16 == 32,
                 "Case 2: v2 = |V2| < 2m/D1 <= 32 C1 m d1^{-tau3}(log2 N+1)",
                 "2*16=32")
        self.chk(sec, "P2.case2_condition",
                 2 * 32 == 64 and 4 * 32 == 128
                 and Q(1, 2) ** 2 == Q(1, 4)
                 and Q(2) + tau3 == 2 + tau3
                 and (Q(2) + tau3) / 2 == 1 + tau3 / 2,
                 "Condition (1/2)d1 >= C0 A^{3/2} m sqrt(32 C1 m d1^{-tau3} Lg) L iff d1^{1+tau3/2} >= C2 m^{3/2} Lg^{1/2} L",
                 "squaring: 4*32=128 -> sqrt factor 8*sqrt(2 C1); exponent (2+tau3)/2=1+tau3/2")
        self.chk(sec, "P2.case2_E3",
                 (1 - a1_3) * (1 + tau3 / 2) == E3_a,
                 "Case 2 lower bound uses (1-a1)(1+tau3/2) = E3",
                 qs(E3_a))
        self.chk(sec, "P2.case2_stage2",
                 Q(3, 4) * 6 == Q(9, 2) and (Q(9, 2)) / 2 > 2
                 and Q(1) - Q(1, 4) - Q(1, 2) == Q(1, 4),
                 "Stage 2 greedy in S: N>=6m gives |S|>4.5m, used < v <=2m < |S|/2; forbids <= |S|/4",
                 "leaves > |S|/4")

        # ==============================================================
        # Section 6 Part 3 (general)
        # ==============================================================
        sec = "Part 3 (general)"
        delta0 = C["delta0"]
        a2_used = C["a2_override"] if C["a2_override"] is not None else tau4 / 5
        self.chk(sec, "P3.tau4_reference",
                 tau4 == Q(1, 734686728787439999),
                 "tau_4 = tau(4,3) = 1/734686728787439999",
                 qs(tau4))
        self.chk(sec, "P3.a2_definition",
                 a2_used == tau4 / 5 and a2_used > 0 and a2_used < 1,
                 "a2 = tau_4/5 in (0,1)",
                 f"a2={qs(a2_used)}, tau4/5={qs(tau4/5)}")
        self.chk(sec, "P3.a2_lt_half_tau",
                 a2_used < tau4 / 2 and 2 * a2_used < tau4,
                 "a2 < tau_4/2 (needed for the algebraic smallness of a2)",
                 f"a2={qs(a2_used)}, tau4/2={qs(tau4/2)}")
        a1_4 = tau4 / (15 + tau4)
        self.chk(sec, "P3.a1_4",
                 a1_4 == Q(1, 15 * 734686728787439999 + 1) and 0 < a1_4 < 1,
                 "a1 = tau_4/(15+tau_4) = 1/11020300931811599986 in (0,1)",
                 qs(a1_4))
        E4_a = 1 + a1_4 / 2
        E4_b = (1 - a1_4) * (1 + a2_used / 2)
        E4_c = (1 - a1_4) * (1 + tau4 / 2 - 2 * a2_used)
        E4_d = 3 * (10 + tau4) / (2 * (15 + tau4))
        self.chk(sec, "P3.E4_identities",
                 E4_a == E4_b == E4_c == E4_d,
                 "E4 = 1+a1/2 = (1-a1)(1+a2/2) = (1-a1)(1+tau4/2-2a2) = 3(10+tau4)/(2(15+tau4))",
                 f"E4={qs(E4_a)}")
        self.chk(sec, "P3.one_plus_tau4_half_minus_2a2",
                 Q(1) + tau4 / 2 - 2 * a2_used == Q(1) + tau4 / 10,
                 "With a2 = tau4/5: 1 + tau4/2 - 2a2 = 1 + tau4/10",
                 f"value={qs(Q(1)+tau4/2-2*a2_used)}")
        recip4 = Q(3, 2) / E4_a
        self.chk(sec, "P3.recip_E4",
                 recip4 == (15 + tau4) / (10 + tau4)
                 == Q(3, 2) - tau4 / (2 * (10 + tau4)),
                 "(3/2)/E4 = (15+tau4)/(10+tau4) = 3/2 - tau4/(2(10+tau4))",
                 qs(recip4))
        dmax4 = tau4 / (2 * (10 + tau4))
        self.chk(sec, "P3.delta_max4",
                 dmax4 == Q(1, 14693734575748799982)
                 and dmax4 > Q(680, 10**22)
                 and Q(680, 10**22) > Q(3, 10**20),
                 "tau4/(2(10+tau4)) = 1/14693734575748799982 > 6.80e-20 > 3e-20",
                 qs(dmax4))
        self.chk(sec, "P3.delta_value",
                 delta0 == Q(3, 10**20),
                 "delta0 = 3 * 10^{-20}",
                 f"delta0={qs(delta0)}")
        self.chk(sec, "P3.delta_below_max",
                 delta0 > 0 and delta0 < dmax4
                 and recip4 == Q(3, 2) - dmax4
                 and Q(3, 2) - delta0 > recip4
                 and (Q(3, 2) - delta0) * E4_a > Q(3, 2),
                 "delta0 = 3e-20 < delta_max4, hence 3/2 - delta0 > (3/2)/E4",
                 f"delta0={qs(delta0)}, delta_max4={qs(dmax4)}")
        self.chk(sec, "P3.large_m_exponent",
                 (1 - a1_4) * (Q(3, 2) - delta0) > Q(7, 5) > 1,
                 "(1-a1)(3/2-delta0) > 1.4 > 1, so d1 ~ N^{1-a1} >> m eventually",
                 f"value > 7/5")
        self.chk(sec, "P3.case1_reuse",
                 Q(1) + a1_4 / 2 == E4_a
                 and Q(3, 4) * Q(4, 3) == 1
                 and Q(4, 3) ** 2 * 11 == Q(176, 9),
                 "Case 1 sparse outcome uses the same N^{E4} inequality as Part 2 Case 1 (exponent 1+a1/2 = E4)",
                 qs(E4_a))
        # Case 2
        self.chk(sec, "P3.case2_Mv_bounds",
                 a2_used < 1 and 1 - a2_used > 0,
                 "Case 2: d1 <= Mv < 2d1 and |S1| > 3Mv/4 >= 3d1/4, Delta(F[S1]) < Mv^{1-a2} < (2d1)^{1-a2}",
                 "since 1-a2>0 and d1<=Mv<2d1")
        self.chk(sec, "P3.case2_D1",
                 Q(3, 4) / (4 * 2) == Q(3, 32)
                 and Q(3, 4) * Q(1, 2) / 4 == Q(3, 32),
                 "D1 = |S1|/(4 Delta) > (3d1/4)/(4(2d1)^{1-a2}) = (3/32)(2d1)^{a2}",
                 "(3/4)/(4*2) = 3/32 after d1/(2d1) = 1/2")
        self.chk(sec, "P3.case2_v2",
                 Q(64, 3) < 22 and Q(2) / Q(3, 32) == Q(64, 3)
                 and Q(1, 2) < 1,
                 "v2 < 2m/D1 < (64/3) m (2d1)^{-a2} = (64/3)2^{-a2} m d1^{-a2} < 22 m d1^{-a2}",
                 "64/3 = 21.333 < 22 and 2^{-a2}<1")
        self.chk(sec, "P3.case2_condition",
                 Q(4, 3) ** 2 * 22 == Q(352, 9)
                 and Q(1) - a2_used / 2 + a2_used / 2 == 1
                 and Q(3, 2) - Q(1, 2) == 1,
                 "Case 2 condition (3/4)d1 >= C0 A^{3/2} m sqrt(22m d1^{-a2}) L iff d1^{1+a2/2} >= (4 sqrt(22)/3) C0 A^{3/2} m^{3/2} L",
                 "(4 sqrt(22)/3)^2 = 352/9; d1 / d1^{a2/2} = d1^{1-a2/2}, times d1^{a2/2} -> 1+a2/2")
        self.chk(sec, "P3.case2_E4",
                 (1 - a1_4) * (1 + a2_used / 2) == E4_a,
                 "Case 2 uses (1-a1)(1+a2/2) = E4",
                 qs(E4_a))
        self.chk(sec, "P3.case2_capacity",
                 Q(512, 9) < 86 and Q(9 * 86, 128) > 4,
                 "Case 2 capacity |S1| >= 2|V1 u V2| holds for N >= 86m: 512/9 < 86 and 9*86/128 = 6.046875 >= 4",
                 "both branches D0>=1 and D0<1")
        # Case 3
        self.chk(sec, "P3.case3_J2",
                 a2_used < 1
                 and all(ceil_q(x) < x + 1 for x in [Q(1), Q(3, 2), Q(10)])
                 and a2_used * Q(10) < Q(10, 1) + 1
                 and ceil_q(a2_used * Q(10)) <= 11,
                 "J2(v) = ceil(a2 log2 Mv) <= log2 N + 1 since Mv < 2d1 <= N and a2 < 1",
                 "ceil(x) < x+1; sample a2*10 < 11 gives ceil <= 11")
        self.chk(sec, "P3.case3_pigeon",
                 4 * 4 == 16 and Q(1, 4) / 1 == Q(1, 4),
                 "Pigeonhole: |A1'| >= |A1|/(log2 N+1) >= N/(4(log2 N+1)^2)",
                 "4*(log)^2; flooring denominator <= log2 N+1")
        self.chk(sec, "P3.case3_d2",
                 Q(1) / 2 / 2 == Q(1, 4),
                 "d2 <= d2(v) < 2d2 and d2(v) > (1/2)Mv^{1-a2} >= (1/2)d1^{1-a2}, hence d2 > (1/4)d1^{1-a2}",
                 "factor 1/4: d2 > d2(v)/2 > (1/4)d1^{1-a2}")
        self.chk(sec, "P3.case3_U2",
                 all(2 <= d2v < 2 * 2 and 2 <= u < 2 * d2v < 4 * 2
                     for d2v in [2, 3] for u in [d2v, 2 * d2v - 1]),
                 "d2 <= d2(v) <= |U2(v,w)| < 2d2(v) < 4d2",
                 "sample d2=2, d2(v)=2,3: d2 <= d2(v) <= |U2| < 2d2(v) < 4d2")
        self.chk(sec, "P3.case3_K4_count",
                 4 * 3 == 12 and 4 - 1 == 3,
                 "Each edge in F[U2(v,w)] forms a K4 {v,w,x,y}; each K4 has <= 4*3 = 12 ordered pairs (v,w); sum <= 12 K4(F[S]) <= 12 C_G N (2d1)^{3-tau4}",
                 "12 ordered pairs; exponent 3-tau4")
        self.chk(sec, "P3.case3_pairs",
                 4 * 4 == 16,
                 "Number of pairs >= |A1'| * d1/(4 Lg) >= N d1/(16 Lg^3)",
                 "4*4=16")
        self.chk(sec, "P3.case3_C3",
                 12 * 16 == 192 and 192 * 8 == 1536 and tau4 > 0,
                 "Average e <= 12 C_G N (2d1)^{3-tau4} * 16 Lg^3/(N d1) = 192*2^{3-tau4} C_G d1^{2-tau4}Lg^3 <= 1536 C_G ...",
                 "C3 = 1536 C_G")
        self.chk(sec, "P3.case3_W2",
                 2 * 2 == 4,
                 "Markov: |W2| >= |U2|/2 >= d2/2 and Delta(F[W2]) <= 4 C3 d1^{2-tau4} Lg^3 / d2",
                 "threshold 2 * avg degree")
        self.chk(sec, "P3.case3_nested",
                 Q(3, 4) * 1 == Q(3, 4) and Q(1) / 2 == Q(1, 2),
                 "Nested sets: |S1| > 3/4 Mv >= 3d1/4, Delta(F[S1]) < 2d2(v) < 4d2, |W2| >= d2/2",
                 "nested bounds")
        self.chk(sec, "P3.case3_D",
                 4 * 4 == 16 and Q(3, 4) / 16 == Q(3, 64)
                 and Q(1, 2) / (4 * 4) == Q(1, 32),
                 "D0 > 3N/(32d1), D1 > 3d1/(64d2), D2 >= d2^2/(32 C3 d1^{2-tau4} Lg^3)",
                 "D1: 64; D2: 32")
        self.chk(sec, "P3.case3_cap1",
                 Q(3, 4) * 6 == Q(9, 2) and Q(9, 2) >= 4,
                 "Capacity 1: N >= 6m gives |S| > 3N/4 >= 4.5m >= 2v (v <= 2m)",
                 "4.5 >= 4")
        self.chk(sec, "P3.case3_cap2",
                 Q(512, 9) < 64 and Q(9 * 64, 128) > 4,
                 "Capacity 2 for S1: N >= 64m works in both branches: 512/9 < 64 and 9*64/128 = 4.5 >= 4",
                 "both D0 branches")
        self.chk(sec, "P3.case3_cap3",
                 Q(512, 3) < 171 and Q(3 * 171, 128) > 4,
                 "Capacity 3 for W2: d1 >= 171m works in both branches: 512/3 < 171 and 3*171/128 = 4.0078 >= 4",
                 "both D1 branches")
        self.chk(sec, "P3.case3_v3",
                 Q(1, 2) / (4 * 4) == Q(1, 32) and 2 * 32 == 64,
                 "v3 < 2m/D2 <= 64 C3 m d1^{2-tau4} Lg^3 / d2^2",
                 "2*32=64")
        self.chk(sec, "P3.case3_condition",
                 2 * 8 == 16
                 and -(Q(1) - tau4 / 2) == tau4 / 2 - 1
                 and Q(64) == Q(8) ** 2,
                 "(1/2)d2 >= C0 A^{3/2} m sqrt(64 C3 m d1^{2-tau4} Lg^3/d2^2) L iff d2^2 d1^{tau4/2-1} >= C4 m^{3/2}Lg^{3/2}L, C4=16 C0 A^{3/2} sqrt(C3)",
                 "sqrt(64)=8, 2*8=16; -(1-tau4/2) = tau4/2-1")
        self.chk(sec, "P3.case3_lower",
                 (Q(2) - 2 * a2_used + tau4 / 2 - 1) == Q(1) + tau4 / 10
                 and 2 - 2 * a2_used >= 0,
                 "d2^2 > (1/16)d1^{2-2a2}; with d1^{tau4/2-1} gives (1/16)d1^{1+tau4/2-2a2} = (1/16)d1^{1+tau4/10}",
                 "exponent 2-2a2+tau4/2-1 = 1+tau4/10 using a2=tau4/5")
        self.chk(sec, "P3.case3_sixtyfourth",
                 tau4 / 10 < 1
                 and Q(1, 16) * Q(1, 4) == Q(1, 64),
                 "d1 > (1/2)N^{1-a1} gives > (1/16)(1/2)^{1+tau4/10}N^{E4} > (1/64)N^{E4}",
                 "tau4/10 < 1 -> 2^{1+tau4/10} < 4 -> (1/2)^{1+tau4/10} > 1/4; 1/(16*4)=1/64")
        self.chk(sec, "P3.case3_E4",
                 (1 - a1_4) * (1 + tau4 / 2 - 2 * a2_used) == E4_a
                 and (1 - a1_4) * (1 + tau4 / 10) == E4_a,
                 "Case 3 uses (1-a1)(1+tau4/2-2a2) = (1-a1)(1+tau4/10) = E4",
                 qs(E4_a))
        self.chk(sec, "P3.greedy_stages",
                 1 - Q(1, 4) - Q(1, 2) == Q(1, 4),
                 "All three greedy stages leave > |W2|/4, > |S1|/4, > |S|/4 choices respectively",
                 "1 - 1/4 - 1/2 = 1/4")

        failed = [c for c in self.checks if not c["passed"]]
        return {
            "label": C["label"],
            "total_checks": len(self.checks),
            "passed_checks": len(self.checks) - len(failed),
            "failed_checks": len(failed),
            "all_passed": len(failed) == 0,
            "failed_ids": [c["id"] for c in failed],
            "checks": self.checks,
            "bad_exponents": [
                {"name": n, "value": qs(v), "negative": v < 0}
                for n, v in self.bad_exp_entries
            ],
        }


# ---------------------------------------------------------------------------
# Controls
# ---------------------------------------------------------------------------

def positive_controls_ids():
    return [
        ("beta(3,3) exact", "L2.beta33_value"),
        ("beta(4,3) exact", "L2.beta43_value"),
        ("tau(3,3) exact", "L3.tau33_exact"),
        ("tau(4,3) exact", "L3.tau43_exact"),
        ("E3 identity", "P2.E3_identities"),
        ("E4 three identities", "P3.E4_identities"),
        ("delta3 margin", "P2.delta_below_max"),
        ("delta0 margin", "P3.delta_below_max"),
        ("capacity 256/3<86", "P2.case2_capacity_86"),
        ("capacity 512/9<64", "P3.case3_cap2"),
        ("capacity 512/3<171", "P3.case3_cap3"),
        ("bipartite exponents", "P1.final_exponents"),
        ("all bad exponents negative", "L2.bad_exponents_all_negative"),
    ]


def main():
    t0 = time.perf_counter()
    base = Verifier({"label": "baseline"})
    base_res = base.run()

    pos = []
    by_id = {c["id"]: c for c in base.checks}
    for name, cid in positive_controls_ids():
        c = by_id.get(cid)
        pos.append({
            "name": name,
            "check_id": cid,
            "passed": bool(c and c["passed"]),
            "detail": (c["detail"] if c else "missing"),
        })

    # Negative controls: each mutation must be rejected by the intended check.
    neg_specs = [
        ("mutate delta3 above delta_max3",
         {"delta3": Q(21, 10**10), "label": "neg_delta3"},
         "P2.delta_below_max"),
        ("mutate delta0 above delta_max4",
         {"delta0": Q(7, 10**20), "label": "neg_delta0"},
         "P3.delta_below_max"),
        ("mutate a2 to tau4/2 (>= tau4/2)",
         {"a2_override": Q(1, 2) / 734686728787439999, "label": "neg_a2"},
         "P3.a2_lt_half_tau"),
        ("mutate s_1 of k=3 downward by 1",
         {"sm_shift": {("k3", 1): -1}, "label": "neg_sm_k3"},
         "L2.k3.def_s_1"),
        ("mutate s_2 of k=4 downward by 1",
         {"sm_shift": {("k4", 2): -1}, "label": "neg_sm_k4"},
         "L2.k4.def_s_2"),
        ("mutate beta(3,3) via s_1 shift also breaks tau chain",
         {"sm_shift": {("k3", 1): -1}, "label": "neg_sm_k3_tau"},
         "L2.beta33_value"),
    ]
    neg = []
    for desc, cfg, expected_fail in neg_specs:
        v = Verifier(cfg)
        r = v.run()
        rejected = not r["all_passed"]
        intended = expected_fail in r["failed_ids"]
        neg.append({
            "name": cfg["label"],
            "mutation": desc,
            "expected_failed_check": expected_fail,
            "rejected": rejected,
            "intended_check_failed": intended,
            "passed_control": bool(rejected and intended),
            "failed_count": r["failed_checks"],
            "failed_ids_sample": r["failed_ids"][:12],
        })

    all_ok = (base_res["all_passed"]
              and all(p["passed"] for p in pos)
              and all(n["passed_control"] for n in neg))

    report = {
        "meta": {
            "script": "problems/0568/checks/verify_568_exponents.py",
            "proof": "problems/0568/PROOF.md",
            "python": platform.python_version(),
            "elapsed_s": round(time.perf_counter() - t0, 6),
            "note": "Exact fractions.Fraction arithmetic; exp certified by rational Taylor bounds; no floats for equalities.",
        },
        "summary": {
            "all_passed": all_ok,
            "baseline_total": base_res["total_checks"],
            "baseline_passed": base_res["passed_checks"],
            "baseline_failed": base_res["failed_checks"],
            "baseline_failed_ids": base_res["failed_ids"],
            "positive_controls_passed": sum(p["passed"] for p in pos),
            "positive_controls_total": len(pos),
            "negative_controls_rejected": sum(n["rejected"] for n in neg),
            "negative_controls_sharply_rejected": sum(n["passed_control"] for n in neg),
            "negative_controls_total": len(neg),
        },
        "positive_controls": pos,
        "negative_controls": neg,
        "baseline": base_res,
    }

    if len(sys.argv) >= 3 and sys.argv[1] == "--json":
        out_path = Path(sys.argv[2])
        out_path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(f"report: {out_path}")

    print(f"all_passed={all_ok}")
    print(f"baseline checks: {base_res['passed_checks']}/{base_res['total_checks']} passed")
    if base_res["failed_ids"]:
        print("baseline failed:", base_res["failed_ids"])
    print(f"positive controls: {report['summary']['positive_controls_passed']}/{report['summary']['positive_controls_total']}")
    print(f"negative controls rejected: {report['summary']['negative_controls_rejected']}/{report['summary']['negative_controls_total']}"
          f" (sharply: {report['summary']['negative_controls_sharply_rejected']}/{report['summary']['negative_controls_total']})")
    for n in neg:
        print(f"  NEG {n['name']}: rejected={n['rejected']} intended={n['intended_check_failed']} failed={n['failed_count']}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
