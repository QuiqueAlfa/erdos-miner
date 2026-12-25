#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verify_barriers.py -- independent exact/numeric verification of four barrier
controls for Erdos Problem #554 (R_k(C_5)/R_k(K_3) -> 0).

Standard library only.  No SAT/ILP/heavy search.  All computations are small
apart from O(log-gamma) evaluations for k <= 10^8.

Sections
  1. Two-player adaptive feedback guessing game (Soriano's game):
       exhaustive check for j in {2,3,4}, d=1 of the bound
       #hit pairs <= 2 d j^(2d-1), strict < j^(2d) for 2d < j;
       positive control j=2,d=1 with an explicit winning strategy;
       full decision-tree enumeration control for j=2,d=1.
  2. Non-uniform sphere-packing ceiling theorem on palettes:
       exact / log-gamma evaluation of the product ceiling for uniform,
       increasing (t_a proportional to a), front-loaded and back-loaded
       profiles at k in {10^4,10^5,10^6,10^8};
       explicit verification of every elementary step of the 10-line
       analytic bound for m > 20*sqrt(k/log k), with k0 = 10^4.
  3. Point-doubled projective plane incidence graph G_q, q in {2,3,4,5}:
       N = 3(q^2+q+1), e = (q^2+q+1)(2q+3), zero C5, every edge in a
       triangle, and exhaustive mutation controls (all point-point and
       line-line edge additions create a C5).
  4. Exact Shearer two-step inequality 2 e(G') <= alpha^2 + alpha(Delta+1)
       on C7, Heawood (14 vertices, girth 6) and K_{a,a} (a=4,5).
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from decimal import Decimal, localcontext
from fractions import Fraction

try:
    sys.set_int_max_str_digits(0)
except Exception:
    pass


# ---------------------------------------------------------------------------
# Generic helpers
# ---------------------------------------------------------------------------

def frac_ratio_str(num: int, den: int) -> str:
    f = Fraction(num, den)
    return f"{f.numerator}/{f.denominator}"


def safe_log(x: float) -> float:
    return math.log(x)


# ===========================================================================
# SECTION 1 -- Adaptive two-player feedback guessing game
# ===========================================================================
#
# Exact game formalised (Soriano, Note I / Note II):
#   - two disjoint alphabets of d labels each: A (x-side) and D (y-side);
#   - times are {0,...,j-1}; x : A -> [j], y : D -> [j] are the arrival times;
#   - players X and Y play simultaneously at each time t = 0,...,j-1:
#       * X knows x and, at time t, before observing time t, guesses any set
#         of D-labels for time t; then X sees which D-labels actually arrive
#         at time t;
#       * Y knows y and symmetrically guesses A-labels, then sees A-arrivals;
#       * a label may be guessed at most once along any play;
#       * they win on (x,y) if some guess equals the actual arrival time.
#
# For d = 1 (one label b on D, one label a on A) the hit behaviour of any
# deterministic adaptive strategy is completely described by reduced
# stopping maps tau_X : [j] -> [j] U {None} (X knows x) and
# tau_Y : [j] -> [j] U {None} (Y knows y):
#   X hits label b iff tau_X(x) = y, Y hits label a iff tau_Y(y) = x.
# The full decision-tree enumeration at j=2 below checks this reduction by
# brute force (including guesses made after an arrival, which never hit).

def adaptive_hits_from_taus(tau_x, tau_y, j):
    """Number of pairs (x,y) in [j]^2 with tau_x(x)=y or tau_y(y)=x."""
    hit_x = set()
    for x in range(j):
        t = tau_x[x]
        if t is not None:
            hit_x.add((x, t))
    hit_y = set()
    for y in range(j):
        t = tau_y[y]
        if t is not None:
            hit_y.add((t, y))
    return len(hit_x | hit_y)


def section1_adaptive_game():
    out = {"title": "adaptive feedback game lower bound (2d >= j)"}
    all_ok = True
    rows = []
    for j in (2, 3, 4):
        d = 1
        # All reduced deterministic adaptive strategies: [j] -> [j] U {None}.
        # Value j encodes None.
        funcs = []
        def rec(pos, cur):
            if pos == j:
                funcs.append(tuple(cur))
                return
            for v in range(j + 1):
                cur.append(v)
                rec(pos + 1, cur)
                cur.pop()
        rec(0, [])
        # Exhaustively check every pair (tau_X, tau_Y).
        max_hits = -1
        argmax = None
        total_pairs = 0
        over_bound = 0
        exact_dist = {}
        # Precompute hit lists for speed.
        graphs = []
        for f in funcs:
            g = set()
            for x, v in enumerate(f):
                if v < j:
                    g.add((x, v))
            graphs.append(g)
        for i, fx in enumerate(funcs):
            gx = graphs[i]
            for k, fy in enumerate(funcs):
                gy = graphs[k]
                # transpose graph of fy
                h = set(gx)
                for y, v in enumerate(fy):
                    if v < j:
                        h.add((v, y))
                c = len(h)
                total_pairs += 1
                if c > max_hits:
                    max_hits = c
                    argmax = (list(fx), list(fy))
                exact_dist[c] = exact_dist.get(c, 0) + 1
                if c > 2 * d * (j ** (2 * d - 1)):
                    over_bound += 1
        bound = 2 * d * (j ** (2 * d - 1))
        total_space = j ** (2 * d)
        # checks
        ok_bound = (over_bound == 0 and max_hits <= bound)
        if j == 2:
            ok_strict = (bound == total_space == 4 and max_hits == total_space)
        else:
            ok_strict = (bound < total_space)
        ok_max = (max_hits == bound)
        # explicit witnesses of equality:
        # diagonal + shift permutation are disjoint partial-function graphs
        fx_diag = tuple(range(j))            # tau_X(x)=x
        fy_shift = tuple((y + 1) % j for y in range(j))  # tau_Y(y)=y+1
        witness_hits = adaptive_hits_from_taus(fx_diag, fy_shift, j)
        ok_witness = (witness_hits == bound)
        ok = ok_bound and ok_strict and ok_max and ok_witness
        all_ok &= ok
        rows.append({
            "j": j, "d": d,
            "num_reduced_strategies_per_player": len(funcs),
            "num_strategy_pairs_checked": total_pairs,
            "bound_2d_j_pow_2d_minus_1": bound,
            "total_pairs_j_pow_2d": total_space,
            "max_hits_found": max_hits,
            "argmax_tau_X": argmax[0], "argmax_tau_Y": argmax[1],
            "strict_bound_lt_total_space": bound < total_space,
            "all_strategies_within_bound": over_bound == 0,
            "max_equals_bound": max_hits == bound,
            "explicit_bound_witness_hits": witness_hits,
            "hit_count_distribution": {str(k): v for k, v in sorted(exact_dist.items())},
            "passed": ok,
        })

    # ---- explicit positive winning strategy for j=2,d=1 -----------------
    # times {0,1}; X: tau_X(x)=x; Y: tau_Y(y)=1-y.
    tau_x = (0, 1)
    tau_y = (1, 0)
    hits = []
    for x in range(2):
        for y in range(2):
            hits.append((x, y, (tau_x[x] == y) or (tau_y[y] == x)))
    positive_all_hit = all(h for _, _, h in hits)
    positive_detail = []
    for x, y, h in hits:
        who = []
        if tau_x[x] == y:
            who.append("X")
        if tau_y[y] == x:
            who.append("Y")
        positive_detail.append({"x": x, "y": y, "hit": h, "by": who})

    # ---- full decision-tree control for j=2,d=1 --------------------------
    # For each known value of own coordinate (0 or 1), a full strategy is:
    #   (g0, g1_if_arrived_at_0, g1_if_not_arrived_at_0), g* in {0,1}
    # with g0=1 forcing no later guess (label already spent).
    per_value = []
    for g0 in (0, 1):
        if g0 == 1:
            per_value.append((1, 0, 0))
        else:
            for ga in (0, 1):
                for gn in (0, 1):
                    per_value.append((0, ga, gn))
    per_value = sorted(set(per_value))
    assert len(per_value) == 5
    full_strats = [(per_value[a], per_value[b]) for a in range(5) for b in range(5)]

    def full_pair_hits(sx, sy):
        # sx indexed by x=0,1 ; sy indexed by y=0,1
        hs = []
        for x in range(2):
            for y in range(2):
                # X knows x, observes D arrivals (y)
                g0, ga, gn = sx[x]
                xhit = False
                spent = False
                if g0 == 1:
                    spent = True
                    if y == 0:
                        xhit = True
                # time 1 (guess made before observing time 1)
                if not spent:
                    g1 = ga if y == 0 else gn
                    if g1 == 1 and y == 1:
                        xhit = True
                # Y knows y, observes A arrivals (x)
                g0, ga, gn = sy[y]
                yhit = False
                spent = False
                if g0 == 1:
                    spent = True
                    if x == 0:
                        yhit = True
                if not spent:
                    g1 = ga if x == 0 else gn
                    if g1 == 1 and x == 1:
                        yhit = True
                hs.append((x, y, xhit or yhit))
        return hs

    max_full_hits = 0
    full_argmax = None
    full_over4 = 0
    full_vs_reduced_mismatch = 0
    full_dist = {}
    for sx in full_strats:
        # reduced tau_X: hit at time 1 only if guess along no-arrival history
        tx = []
        for x in range(2):
            g0, ga, gn = sx[x]
            if g0 == 1:
                tx.append(0)
            elif gn == 1:
                tx.append(1)
            else:
                tx.append(None)
        for sy in full_strats:
            ty = []
            for y in range(2):
                g0, ga, gn = sy[y]
                if g0 == 1:
                    ty.append(0)
                elif gn == 1:
                    ty.append(1)
                else:
                    ty.append(None)
            hs = full_pair_hits(sx, sy)
            c = sum(1 for _, _, h in hs if h)
            full_dist[c] = full_dist.get(c, 0) + 1
            if c > 4:
                full_over4 += 1
            if c > max_full_hits:
                max_full_hits = c
                full_argmax = (sx, sy)
            # compare with reduced hit set
            for x, y, h in hs:
                red = (tx[x] == y) or (ty[y] == x)
                if h != red:
                    full_vs_reduced_mismatch += 1
    full_ok = (max_full_hits == 4 and full_over4 == 0 and
               full_vs_reduced_mismatch == 0)
    all_ok &= positive_all_hit and full_ok

    out.update({
        "rows": rows,
        "positive_control_j2_d1": {
            "times": [0, 1],
            "tau_X": list(tau_x),
            "tau_Y": list(tau_y),
            "wins_all_pairs": positive_all_hit,
            "pairs": positive_detail,
            "passed": positive_all_hit,
        },
        "full_tree_control_j2_d1": {
            "strategies_per_player": len(full_strats),
            "pairs_checked": len(full_strats) ** 2,
            "max_hits_found": max_full_hits,
            "pairs_over_4": full_over4,
            "mismatches_full_vs_reduced_hit_sets": full_vs_reduced_mismatch,
            "hit_count_distribution": {str(k): v for k, v in sorted(full_dist.items())},
            "passed": full_ok,
        },
        "passed": all_ok,
    })
    return out


# ===========================================================================
# SECTION 2 -- Non-uniform sphere-packing ceiling theorem
# ===========================================================================
#
# Stage a = 1,...,s has block size t_a >= 1.  K_0 = 0, K_a = K_{a-1}+t_a
# (cumulative palette size), sum_{a=1}^s t_a = K_s <= k.
# Stage 1 is the initial trivial block (binom(t_1,t_1)=1).  For a >= 2 the
# active distance threshold is d_a = ceil((a-1)/2) = a//2 and the packing
# radius is r_a = floor((d_a-1)/2) = (a//2 - 1)//2 = floor((a-2)/4).
# The family F_a of t_a-subsets of [K_a] has min distance >= d_a, hence
#   |F_a| <= binom(K_a,t_a),
#   |F_a| <= binom(K_a,t_a) / (binom(t_a,r_a) binom(K_{a-1},r_a)) (r_a>=1),
# the second because Hamming balls of radius r_a around F_a are disjoint
# and each has volume >= binom(t_a,r_a) binom(K_a - t_a,r_a) and
# K_a - t_a = K_{a-1}.  Stage product N_s = prod_a |F_a|.
#
# The 10-line analytic proof (also checked step by step below):
#  L1  prod_a binom(K_a,t_a) = multinomial(K_s; t_1,...,t_s)
#                           <= multinomial(k; t_1,...,t_s,k-K_s) <= (s+1)^k <= (2s)^k
#  L2  for a>=6: r_a >= (a-5)/4, t_a >= (a-1)/2, hence
#         t_a/r_a >= 2(a-1)/(a-2) > 2,
#         K_{a-1} >= sum_{j=2}^{a-1} ceil((j-1)/2) = floor((a-1)^2/4)
#                  >= (a-1) r_a, so K_{a-1}/r_a >= a-1,
#         log Q_a >= r_a log(2(a-1)) >= ((a-5)/4) log a.
#  L3  S(s) := sum_{a=6}^s log Q_a >= sum_{a=ceil(s/2)}^s (a-5)/4 log a
#           >= (log(s/2)/8) sum_{a=ceil(s/2)}^s a >= 3 s^2 log(s/2)/64
#           (for s >= 20) >= 3 s^2 log s / 80 (for s >= 32).
#  L4  If s > 20 sqrt(k/log k) and k >= 10^4 then s >= 660 >= 32 and
#         log s > log 20 + (log k - log log k)/2 >= log k / 4,
#      because 0.5 x - log x + 2 log 20 > 0 for x=log k >= log(10^4)
#      (increasing for x>2).
#  L5  Therefore S(s) >= (3/80) s^2 log s >= (3/320) s^2 log k
#      >= (1/160) s^2 log k.
#  L6  log N_s <= k log(2s) - (1/160) s^2 log k.
#  L7  For s > 20 sqrt(k/log k), write u = s/(20 sqrt(k/log k)) > 1:
#         k log(40 sqrt(k/log k)) - [k log(2s) - s^2 log k/160]
#           = k ( (5/2) u^2 - log u ) >= k ( (5/2) u^2 - u + 1 ) > 0,
#      since log u <= u-1 and 5u^2 - 2u + 2 > 0.
#  L8  If s <= 20 sqrt(k/log k), L1 directly gives
#         log N_s <= k log(2s) <= k log(40 sqrt(k/log k)).
#  Hence N_s <= (40 sqrt(k/log k))^k for every s, every non-uniform profile,
#  for all k >= k0 = 10^4.

K0_ANALYTIC = 10 ** 4
K_VALUES = (10 ** 4, 10 ** 5, 10 ** 6, 10 ** 8)


def r_of_a(a: int) -> int:
    """Packing radius r_a for stage a>=2; r_1 := 0 (stage 1 is trivial)."""
    if a <= 1:
        return 0
    d = (a - 1 + 1) // 2  # ceil((a-1)/2)
    return (d - 1) // 2


def d_of_a(a: int) -> int:
    if a <= 1:
        return 0
    return (a - 1 + 1) // 2


def log_comb(n: int, r: int) -> float:
    if r < 0 or r > n:
        return float("-inf")
    if r == 0 or r == n:
        return 0.0
    return (math.lgamma(n + 1.0) - math.lgamma(r + 1.0)
            - math.lgamma(n - r + 1.0))


def log_ceiling(k: int) -> float:
    """log((40 sqrt(k/log k))^k)."""
    lk = math.log(k)
    return k * (math.log(40.0) + 0.5 * (lk - math.log(lk)))


def feval_profile_logs(t):
    """Return (log_N_s, log_trivial_product, list_of_stage_logs) for t-list."""
    s = len(t)
    K = 0
    log_prod = 0.0
    log_plain = 0.0
    stages = []
    for idx, ta in enumerate(t, start=1):
        Kprev = K
        K += ta
        a = idx
        if a == 1:
            # K_1 = t_1 so binom = 1
            lb = 0.0
            lpen = 0.0
        else:
            lb = log_comb(K, ta)
            r = r_of_a(a)
            if r >= 1:
                lq = log_comb(ta, r) + log_comb(Kprev, r)
                # Q >= 1 exactly; guard numeric noise
                lpen = lq if lq > 0.0 else 0.0
            else:
                lpen = 0.0
        lf = lb - lpen  # min(binom, binom/Q) = binom/Q for Q>=1
        log_prod += lf
        log_plain += lb
        stages.append({"a": a, "t": ta, "K": K, "r": r_of_a(a) if a >= 2 else 0,
                       "log_binom": lb, "log_Q": lpen, "log_factor": lf})
    return log_prod, log_plain, stages


def exact_profile_product(t):
    """Exact integer product prod_a min(binom(K_a,t_a), binom/Q)."""
    K = 0
    prod = 1
    for idx, ta in enumerate(t, start=1):
        Kprev = K
        K += ta
        a = idx
        if a == 1:
            continue
        b = math.comb(K, ta)
        r = r_of_a(a)
        if r >= 1:
            q = math.comb(ta, r) * math.comb(Kprev, r)
            # min(b, b//q)? Exact quotient is rational; but |F_a| is an
            # integer <= floor(b/q), and the ceiling uses the rational
            # value b/q.  For comparing exact N_s we keep the rational
            # factor via Fraction or floor conservatively?  The theorem
            # upper bound is rational b/q; use Fraction-free check by
            # comparing product of numerators/denominators later.  Here
            # we return exact floor upper bound (integer >= any |F_a|).
            b = b // q if q > 0 else b
        prod *= b
    return prod


def balanced_alloc(k, s, mins, weights):
    """Allocate integer t_a >= mins[a], sum <= k, remaining proportional to weights."""
    base = list(mins)
    rem = k - sum(base)
    if rem < 0:
        return None
    W = sum(weights)
    if W <= 0:
        W = s
        weights = [1] * s
    add = [0] * s
    used = 0
    # integer proportional allocation (weights may be floats)
    wsum = float(W)
    for i in range(s):
        ai = int((rem * float(weights[i])) / wsum)
        add[i] = ai
        used += ai
    leftover = rem - used
    # distribute leftover (at most s) to early positions deterministically
    i = 0
    while leftover > 0:
        add[i] += 1
        leftover -= 1
        i = (i + 1) % s
    t = [base[i] + add[i] for i in range(s)]
    if sum(t) > k:
        return None
    return t


def make_min_profile(s):
    """Minimal feasible positive profile: t_1=1, t_a=ceil((a-1)/2) for a>=2."""
    t = [1] * s
    for a in range(2, s + 1):
        t[a - 1] = d_of_a(a)
    return t


def max_stages_for_budget(k):
    """Largest s with minimal sum t_a <= k."""
    lo, hi = 1, 2 * int(math.isqrt(k)) + 10
    best = 1
    while lo <= hi:
        mid = (lo + hi) // 2
        if sum(make_min_profile(mid)) <= k:
            best = mid
            lo = mid + 1
        else:
            hi = mid - 1
    return best


def s_grid(smax):
    vals = set()
    for x in (2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 30, 50, 75, 100, 150, 200):
        if x <= smax:
            vals.add(x)
    p = 256
    while p <= smax:
        vals.add(p)
        p *= 2
    for f in (0.01, 0.03, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0):
        x = int(smax * f)
        if x >= 1:
            vals.add(x)
    vals.add(smax)
    return sorted(x for x in vals if 1 <= x <= smax)


def build_profiles(k):
    """Return dict family -> list of (name, t-list)."""
    smax = max_stages_for_budget(k)
    s_vals = s_grid(smax)
    profiles = {"uniform": [], "increasing": [], "front_loaded": [], "back_loaded": []}

    # Uniform: only feasible if balanced t >= d_s.
    for s in s_vals:
        mins = make_min_profile(s)
        q = k // s
        if q < max(mins):
            # balanced cannot satisfy minimum at last active stage
            continue
        rem = k - q * s
        t = [q + (1 if i < rem else 0) for i in range(s)]
        if all(t[i] >= mins[i] for i in range(s)):
            profiles["uniform"].append((f"uniform_s{s}", t))

    # Increasing: t_a proportional to a, respecting minimums.
    for s in s_vals:
        mins = make_min_profile(s)
        if sum(mins) > k:
            continue
        weights = [a for a in range(1, s + 1)]
        t = balanced_alloc(k, s, mins, weights)
        if t is not None:
            profiles["increasing"].append((f"increasing_s{s}", t))

    # Front-loaded profiles:
    #  (a) extreme: all excess budget in stage 1, later stages minimal;
    #  (b) smooth decreasing weights w_a=(s-a+1)^2.
    for s in s_vals:
        mins = make_min_profile(s)
        rest = sum(mins[1:])
        if rest + 1 <= k:
            t = list(mins)
            t[0] = k - rest  # all slack at stage 1
            if t[0] >= 1:
                profiles["front_loaded"].append((f"front_extreme_s{s}", t))
        weights = [(s - i) * (s - i) for i in range(s)]  # decreasing
        t2 = balanced_alloc(k, s, mins, weights)
        if t2 is not None:
            profiles["front_loaded"].append((f"front_quad_s{s}", t2))

    # Back-loaded profiles:
    #  (a) extreme: all excess budget in last stage;
    #  (b) smooth increasing weights (exponential ratio up to e^40).
    for s in s_vals:
        mins = make_min_profile(s)
        rest = sum(mins[:-1])
        if rest + 1 <= k and s >= 2:
            t = list(mins)
            t[-1] = k - rest
            if t[-1] >= 1:
                profiles["back_loaded"].append((f"back_extreme_s{s}", t))
        if s >= 2:
            weights = [math.exp(40.0 * i / (s - 1)) for i in range(s)]
            t2 = balanced_alloc(k, s, mins, weights)
            if t2 is not None:
                profiles["back_loaded"].append((f"back_exp_s{s}", t2))
    return profiles, smax


def check_analytic_steps():
    """Verify elementary inequalities of the 10-line proof (explicit checks)."""
    res = {"k0": K0_ANALYTIC, "steps": {}, "passed": True}
    ok = True

    # Step L2 algebraic identities / lower bounds for a>=6 (checked exact over
    # a wide range; the algebra is valid for all a>=6 as documented).
    l2_ok = True
    l2_samples = []
    for a in range(6, 5001):
        ra = r_of_a(a)
        da = d_of_a(a)
        cond1 = 4 * ra >= a - 5          # r_a >= (a-5)/4
        # t_a >= (a-1)/2 and r_a <= (a-2)/4 => t_a/r_a >= 2(a-1)/(a-2) >= 2
        cond2 = 2 * (a - 2) >= (a - 1)   # 2(a-1)/(a-2) > 2
        # K_{a-1} (minimal) = sum_{j=2}^{a-1} ceil((j-1)/2) = floor((a-1)^2/4)
        Kmin = ((a - 1) * (a - 1)) // 4
        cond3 = Kmin >= (a - 1) * ra
        cond4 = 2 * (a - 1) >= a         # log(2(a-1)) >= log(a)
        if not (cond1 and cond2 and cond3 and cond4):
            l2_ok = False
            break
        if a in (6, 7, 8, 9, 10, 20, 100, 5000):
            l2_samples.append({"a": a, "r_a": ra, "d_a": da,
                               "Kmin_a-1": Kmin, "Kmin_ge_(a-1)r": Kmin >= (a - 1) * ra})
    res["steps"]["L2_stage_inequalities"] = {
        "range_checked": [6, 5000], "all_ok": l2_ok, "samples": l2_samples}
    ok &= l2_ok

    # Step L3: sum bound S(s) >= 3 s^2 log(s/2)/64 for s>=20.
    # 1) exact combin identity: sum_{i=ceil(s/2)}^s i >= 3 s^2/8.
    l3_ok = True
    for s in range(20, 20001):
        h = (s + 1) // 2
        if h < 10:  # need a>=10 so a-5>=a/2
            l3_ok = False
            break
        lhs = sum(range(h, s + 1))
        if 8 * lhs < 3 * s * s:
            l3_ok = False
            break
    res["steps"]["L3_half_sum_ge_3s2_over_8"] = {"range_checked": [20, 20000], "ok": l3_ok}
    ok &= l3_ok

    # 2) log(s/2) >= (4/5) log(s) for s>=32.
    l3b_ok = True
    for s in range(32, 20001):
        if math.log(s / 2.0) + 1e-12 < 0.8 * math.log(s):
            l3b_ok = False
            break
    # 3) S_lb1 = 3 s^2 log(s/2)/64 >= S_lb2 = 3 s^2 log(s)/80 for s>=32:
    #    0.8 log s >= log(s/2) -> 1.6 s^{0.8} >= s -> s^{0.2} <= 1.6? Actually
    #    log(s/2) >= 0.8 log s iff log 2 <= 0.2 log s iff s >= 2^5 = 32.
    l3c_ok = (2 ** 5 == 32)
    res["steps"]["L3_log_half_ge_4over5_log"] = {
        "range_checked": [32, 20000], "ok": l3b_ok, "s_min_threshold": 32, "identity_ok": l3c_ok}
    ok &= l3b_ok and l3c_ok

    # Step L4: s > 20 sqrt(k/log k), k>=10^4 => s>=660 and log s >= (1/4)log k.
    l4_ok = True
    l4_samples = []
    for k in (10 ** 4, 10 ** 5, 10 ** 6, 10 ** 8):
        thr = 20.0 * math.sqrt(k / math.log(k))
        s_min = int(math.floor(thr)) + 1
        cond_s = s_min >= 32 and s_min >= 660
        cond_log = math.log(s_min) + 1e-12 >= 0.25 * math.log(k)
        if not (cond_s and cond_log):
            l4_ok = False
        l4_samples.append({"k": k, "threshold": thr, "s_min": s_min,
                           "s_min_ge_660": s_min >= 660,
                           "log_s_min": math.log(s_min),
                           "log_k_over_4": 0.25 * math.log(k),
                           "log_ge_quarter": cond_log})
    # monotonicity certificate for f(x)=0.5x - log x + 2 log 20, x=log k>=log(10^4)
    x0 = math.log(K0_ANALYTIC)
    f0 = 0.5 * x0 - math.log(x0) + 2 * math.log(20.0)
    # f'(x) = 0.5 - 1/x > 0 for x>2, and x0>2
    deriv_ok = x0 > 2.0
    l4_ok &= (f0 > 0 and deriv_ok)
    res["steps"]["L4_threshold_implies_log_s_ge_quarter_log_k"] = {
        "samples": l4_samples, "f_logk_min": f0, "x0": x0,
        "derivative_positive_for_x_gt_2": deriv_ok, "ok": l4_ok}
    ok &= l4_ok

    # Step L5: (3/80) s^2 log s >= (3/320) s^2 log k >= (1/160) s^2 log k.
    l5_ok = (3 * 4 == 12 and 3 * 2 == 6)  # 3/80 = 4*(3/320); 3/320 > 1/160 iff 6>2
    l5_ok = (Fraction(3, 80) == 4 * Fraction(3, 320) and
             Fraction(3, 320) >= Fraction(1, 160))
    res["steps"]["L5_penalty_constants"] = {
        "3/80": str(Fraction(3, 80)), "3/320": str(Fraction(3, 320)),
        "1/160": str(Fraction(1, 160)), "ok": l5_ok}
    ok &= l5_ok

    # Step L7: scalar implication for u>1:
    # D(u)/k = (5/2)u^2 - log u; check >= (5/2)u^2 - u + 1 > 0.
    l7_ok = True
    l7_min = None
    # analytic: 5u^2 - 2u + 2 > 0 since discriminant 4-40<0 and leading >0
    # verify on a dense grid plus large values
    us = [1.0 + i * 0.001 for i in range(0, 5000)]
    us += [10.0 ** e for e in range(1, 7)]
    us += [1.0 + 10 ** (-e) for e in range(1, 10)]
    for u in us:
        val = 2.5 * u * u - math.log(u)
        if val <= 0 or val < 2.5 * u * u - u + 1.0 - 1e-12:
            l7_ok = False
            break
        if l7_min is None or val < l7_min:
            l7_min = val
    # symbolic coefficient check
    disc = (-2) ** 2 - 4 * 5 * 2  # = -36 < 0
    if not disc < 0:
        l7_ok = False
    res["steps"]["L7_scalar_ceiling_implication"] = {
        "u_samples": len(us), "min_value_on_u_ge_1_grid": l7_min,
        "quadratic_discriminant_5u2_minus_2u_plus_2": disc,
        "ok": l7_ok}
    ok &= l7_ok

    # Step L8: trivial branch check: for s <= 20 sqrt(k/log k), 2s <= 40 sqrt(k/log k).
    l8_ok = True
    for k in K_VALUES:
        thr = 20.0 * math.sqrt(k / math.log(k))
        if not (2.0 * thr <= 40.0 * math.sqrt(k / math.log(k)) + 1e-9):
            l8_ok = False
    res["steps"]["L8_trivial_branch_bound"] = {"ok": l8_ok}
    ok &= l8_ok

    # Step L6 / L7 numeric verification for m above threshold: lower bound
    # chain S_lb(m) >= m^2 log k / 160 and ceiling implication on samples.
    l6_ok = True
    l6_samples = []
    for k in K_VALUES:
        thr = 20.0 * math.sqrt(k / math.log(k))
        base_m = int(math.floor(thr)) + 1
        ms = [base_m, base_m + 1, base_m + 10,
              int(math.ceil(1.5 * thr)), int(math.ceil(3.0 * thr)),
              int(math.ceil(10.0 * thr)), 10 ** 12]
        for m in ms:
            if m <= thr:
                continue
            # L3 lower bound numerical value (using direct expression)
            S_lb = 3.0 * (m * m) * math.log(m / 2.0) / 64.0
            need = (m * m) * math.log(k) / 160.0
            if S_lb + 1e-6 < need:
                l6_ok = False
            # scalar ceiling inequality check
            lhs = k * math.log(2.0 * m) - (m * m) * math.log(k) / 160.0
            rhs = log_ceiling(k)
            if lhs > rhs + 1e-6:
                l6_ok = False
            if len(l6_samples) < 12:
                l6_samples.append({
                    "k": k, "m": m, "S_lb": S_lb, "need": need,
                    "margin_penalty": S_lb - need,
                    "analytic_lhs": lhs, "ceiling_log": rhs,
                    "ceiling_minus_lhs": rhs - lhs})
    res["steps"]["L6_penalty_and_scalar_samples"] = {
        "samples": l6_samples, "ok": l6_ok}
    ok &= l6_ok

    res["passed"] = ok
    return res


def section2_sphere_packing_ceiling():
    out = {"title": "non-uniform sphere-packing ceiling theorem"}
    all_ok = True
    k_results = []
    for k in K_VALUES:
        log_ceil = log_ceiling(k)
        profiles, smax = build_profiles(k)
        fam_summaries = {}
        best_log = float("-inf")
        best_desc = None
        worst_headroom = float("inf")
        total_configs = 0
        family_ok = True
        exact_checks = []
        analytic_bound_empirical_ok = True
        multinomial_bound_ok = True
        for fam, plist in profiles.items():
            fam_best = float("-inf")
            fam_best_name = None
            fam_count = 0
            fam_viol = 0
            max_plain = float("-inf")
            for name, t in plist:
                total_configs += 1
                fam_count += 1
                # feasibility checks
                if sum(t) > k or any(x < 1 for x in t):
                    fam_viol += 1
                    continue
                okmin = True
                for idx, x in enumerate(t, start=1):
                    if idx >= 2 and x < d_of_a(idx):
                        okmin = False
                        break
                if not okmin:
                    fam_viol += 1
                    continue
                lp, lplain, stages = feval_profile_logs(t)
                s = len(t)
                # multinomial bound: plain product <= k log(s+1) <= k log(2s)
                if lplain > k * math.log(s + 1) + 1e-3:
                    multinomial_bound_ok = False
                if lplain > k * math.log(2 * s) + 1e-3:
                    multinomial_bound_ok = False
                # empirical form of analytic bound (L1+L5/L6) for feasible s
                emp_rhs = k * math.log(2.0 * s) - (s * s) * math.log(k) / 160.0
                if lp > emp_rhs + 1e-3:
                    analytic_bound_empirical_ok = False
                if lp > log_ceil + 1e-6:
                    fam_viol += 1
                headroom = log_ceil - lp
                if headroom < worst_headroom:
                    worst_headroom = headroom
                if lp > fam_best:
                    fam_best = lp
                    fam_best_name = name
                    fam_best_t = t
                if lp > best_log:
                    best_log = lp
                    best_desc = {"family": fam, "name": name, "s": s,
                                 "sum_t": sum(t),
                                 "log_N_s": lp, "log_plain_multinomial": lplain,
                                 "log_ceiling": log_ceil, "headroom": headroom}
            if fam_viol > 0 or fam_best == float("-inf"):
                family_ok = False
            fam_summaries[fam] = {
                "configs_checked": fam_count,
                "violations_or_infeasible": fam_viol,
                "max_log_N_s": fam_best,
                "argmax_name": fam_best_name,
                "argmax_s": len(fam_best_t) if fam_best_name else None,
                "argmax_sum_t": sum(fam_best_t) if fam_best_name else None,
                "log_ceiling": log_ceil,
                "min_headroom": (log_ceil - fam_best) if fam_best != float("-inf") else None,
            }
            # Keep max config for k=1e4 exact check.
            if k == K_VALUES[0] and fam_best_name is not None:
                exact_checks.append((fam, fam_best_name, list(fam_best_t)))
        # exact integer check for the maximizing configurations at k=10^4
        exact_detail = []
        if k == K_VALUES[0]:
            for fam, name, t in exact_checks:
                # Exact rational product comparison via numerator/denominator
                # and high-precision Decimal logarithm.
                K = 0
                num_prod = 1
                den_prod = 1
                for idx, ta in enumerate(t, start=1):
                    Kprev = K
                    K += ta
                    a = idx
                    if a == 1:
                        continue
                    b = math.comb(K, ta)
                    r = r_of_a(a)
                    if r >= 1:
                        q = math.comb(ta, r) * math.comb(Kprev, r)
                        den_prod *= q
                    num_prod *= b
                # rational N_s <= num_prod/den_prod; compare log(num/den)
                with localcontext() as ctx:
                    ctx.prec = 70
                    numD = Decimal(num_prod)
                    denD = Decimal(den_prod)
                    lkD = Decimal(k).ln()
                    llkD = lkD.ln()
                    logN_D = numD.ln() - denD.ln()
                    ceilD = Decimal(k) * (Decimal(40).ln() + Decimal("0.5") * (lkD - llkD))
                    diffD = ceilD - logN_D
                    ex_ok = diffD > Decimal("0") and logN_D > Decimal("-1e30")
                exact_detail.append({
                    "family": fam, "config": name, "s": len(t), "sum_t": sum(t),
                    "num_digits": len(str(num_prod)),
                    "den_digits": len(str(den_prod)),
                    "decimal_precision": 70,
                    "log_N_decimal": str(logN_D)[:40],
                    "log_ceiling_decimal": str(ceilD)[:40],
                    "ceiling_minus_logN_decimal": str(diffD)[:40],
                    "passed": bool(ex_ok),
                })
                if not ex_ok:
                    family_ok = False
        k_ok = family_ok and multinomial_bound_ok and analytic_bound_empirical_ok
        all_ok &= k_ok
        k_results.append({
            "k": k,
            "log_ceiling": log_ceil,
            "base_ceiling": 40.0 * math.sqrt(k / math.log(k)),
            "smax_feasible": smax,
            "num_configs_checked": total_configs,
            "families": fam_summaries,
            "best_config_found": best_desc,
            "global_min_headroom": worst_headroom,
            "multinomial_bound_ok": multinomial_bound_ok,
            "analytic_bound_empirical_ok": analytic_bound_empirical_ok,
            "exact_k1e4_checks": exact_detail,
            "passed": k_ok,
        })

    analytic = check_analytic_steps()
    all_ok &= analytic["passed"]
    out.update({
        "k0": K0_ANALYTIC,
        "k_values": list(K_VALUES),
        "k_results": k_results,
        "analytic_steps": analytic,
        "passed": all_ok,
    })
    return out


# ===========================================================================
# SECTION 3 -- Point-doubled projective plane incidence graph
# ===========================================================================

class Field:
    def __init__(self, q):
        self.q = q
        if q in (2, 3, 5):
            self.is_prime = True
            self.elems = list(range(q))
            self.add_t = [[(a + b) % q for b in range(q)] for a in range(q)]
            self.mul_t = [[(a * b) % q for b in range(q)] for a in range(q)]
            self.neg_t = [(-a) % q for a in range(q)]
        elif q == 4:
            self.is_prime = False
            # elements encoded 0=0, 1=1, 2=x, 3=1+x, x^2 = x+1
            self.elems = [0, 1, 2, 3]
            def add4(a, b):
                return a ^ b
            def mul4(a, b):
                a0, a1 = a & 1, (a >> 1) & 1
                b0, b1 = b & 1, (b >> 1) & 1
                c0 = (a0 * b0 + a1 * b1) & 1
                c1 = (a0 * b1 + a1 * b0 + a1 * b1) & 1
                return c0 | (c1 << 1)
            self.add_t = [[add4(a, b) for b in range(4)] for a in range(4)]
            self.mul_t = [[mul4(a, b) for b in range(4)] for a in range(4)]
            self.neg_t = [a for a in range(4)]  # characteristic 2
        else:
            raise ValueError(q)
        self.zero = 0
        self.one = 1
        # inverse table for nonzero elements
        self.inv_t = [None] * self.q
        for a in self.elems:
            if a == 0:
                continue
            for b in self.elems:
                if self.mul_t[a][b] == 1:
                    self.inv_t[a] = b
                    break
            if self.inv_t[a] is None:
                raise AssertionError("field has no inverse")

    def add(self, a, b):
        return self.add_t[a][b]

    def mul(self, a, b):
        return self.mul_t[a][b]

    def inv(self, a):
        if a == 0:
            raise ZeroDivisionError
        return self.inv_t[a]

    def check_axioms(self):
        q = self.q
        E = self.elems
        # addition abelian group, multiplication abelian group on nonzero, distributivity
        for a in E:
            for b in E:
                if self.add(a, b) != self.add(b, a):
                    return False
                if self.mul(a, b) != self.mul(b, a):
                    return False
                for c in E:
                    if self.add(self.add(a, b), c) != self.add(a, self.add(b, c)):
                        return False
                    if self.mul(self.mul(a, b), c) != self.mul(a, self.mul(b, c)):
                        return False
                    if self.mul(a, self.add(b, c)) != self.add(self.mul(a, b), self.mul(a, c)):
                        return False
        for a in E:
            if self.add(a, 0) != a or self.mul(a, 1) != a:
                return False
            if self.add(a, self.neg_t[a]) != 0:
                return False
            if a != 0 and self.mul(a, self.inv(a)) != 1:
                return False
        return True


def projective_plane(q: int):
    F = Field(q)
    assert F.check_axioms()
    # Normalized projective points/dual coordinates: first nonzero coordinate = 1.
    def normalize(vec):
        for x in vec:
            if x != 0:
                inv = F.inv(x)
                return tuple(F.mul(inv, y) for y in vec)
        return None
    pts_set = set()
    for a in F.elems:
        for b in F.elems:
            for c in F.elems:
                if a == 0 and b == 0 and c == 0:
                    continue
                pts_set.add(normalize((a, b, c)))
    pts = sorted(pts_set)
    lines = sorted(pts_set)  # dual coordinates represent lines
    n_expected = q * q + q + 1
    assert len(pts) == n_expected, (q, len(pts), n_expected)
    assert len(lines) == n_expected
    # incident[i][j] iff point i lies on line j: dot product = 0
    incident = [[False] * n_expected for _ in range(n_expected)]
    for i, p in enumerate(pts):
        for j, l in enumerate(lines):
            s = 0
            for k in range(3):
                s = F.add(s, F.mul(p[k], l[k]))
            incident[i][j] = (s == 0)
    # plane sanity: each line has q+1 points, each point on q+1 lines,
    # any two points share exactly one line
    for j in range(n_expected):
        deg = sum(1 for i in range(n_expected) if incident[i][j])
        assert deg == q + 1, (q, j, deg)
    for i in range(n_expected):
        deg = sum(1 for j in range(n_expected) if incident[i][j])
        assert deg == q + 1, (q, i, deg)
    for i1 in range(n_expected):
        for i2 in range(i1 + 1, n_expected):
            cnt = sum(1 for j in range(n_expected) if incident[i1][j] and incident[i2][j])
            assert cnt == 1, (q, i1, i2, cnt)
    return F, pts, lines, incident


def build_doubled_graph(q: int, incident):
    n = q * q + q + 1
    N = 3 * n
    # vertex ids: points 0..n-1, lines n..2n-1, twins 2n..3n-1
    adj = [set() for _ in range(N)]
    edges = []
    def add_edge(u, v):
        if v not in adj[u]:
            adj[u].add(v)
            adj[v].add(u)
            edges.append((u, v))
    for i in range(n):
        for j in range(n):
            if incident[i][j]:
                add_edge(i, n + j)          # point-line
                add_edge(2 * n + i, n + j)  # twin-line
        add_edge(i, 2 * n + i)              # point-twin
    e_expected = n * (2 * q + 3)
    assert len(edges) == e_expected, (q, len(edges), e_expected)
    assert N == 3 * n
    return N, adj, edges


def adj_to_masks(adj, N):
    masks = [0] * N
    for u in range(N):
        m = 0
        for v in adj[u]:
            m |= (1 << v)
        masks[u] = m
    return masks


def count_c5_and_witness(adj, masks, N, want_count=True):
    """Exact count/witness of simple 5-cycles, counting each once at its min vertex."""
    cnt = 0
    witness = None
    # masks of vertices > v
    allmask = (1 << N) - 1
    for v in range(N):
        gt = allmask ^ ((1 << (v + 1)) - 1)
        nv = [a for a in adj[v] if a > v]
        nv.sort()
        m = len(nv)
        for i in range(m):
            a = nv[i]
            for j in range(i + 1, m):
                b = nv[j]
                # x in N(a), x>v, x != b, x != a, x != v
                for x in adj[a]:
                    if x <= v or x == b or x == a:
                        continue
                    ybits = masks[b] & masks[x] & gt
                    ybits &= ~(1 << a)
                    ybits &= ~(1 << b)
                    ybits &= ~(1 << x)
                    if ybits:
                        if want_count:
                            cnt += ybits.bit_count()
                        if witness is None:
                            lsb = ybits & -ybits
                            y = lsb.bit_length() - 1
                            witness = [v, a, x, y, b]
                        if not want_count:
                            return 1, witness
    return cnt, witness


def find_c5(adj, N):
    masks = adj_to_masks(adj, N)
    _, w = count_c5_and_witness(adj, masks, N, want_count=False)
    return w


def triangle_stats(adj, masks, N, edges):
    """Return (#triangles, #edges in >=1 triangle, list edges not in triangle)."""
    tri = 0
    # count triangles with u<v<w
    for u in range(N):
        nu = [v for v in adj[u] if v > u]
        for idx, v in enumerate(nu):
            common = masks[u] & masks[v]
            if common:
                # w > v
                gt = ((1 << N) - 1) ^ ((1 << (v + 1)) - 1)
                tri += (common & gt).bit_count()
    covered = 0
    uncovered = []
    for (u, v) in edges:
        if masks[u] & masks[v]:
            covered += 1
        else:
            uncovered.append((u, v))
    return tri, covered, uncovered


def section3_projective_planes():
    out = {"title": "point-doubled projective plane C5-free graph with all edges in triangles"}
    all_ok = True
    rows = []
    # positive control of C5 counter on a standalone C5
    N_c5 = 5
    adj_c5 = [set() for _ in range(N_c5)]
    for i in range(5):
        j = (i + 1) % 5
        adj_c5[i].add(j); adj_c5[j].add(i)
    masks_c5 = adj_to_masks(adj_c5, N_c5)
    c5_control_cnt, c5_control_w = count_c5_and_witness(adj_c5, masks_c5, N_c5, True)
    c5_detector_ok = (c5_control_cnt == 1 and c5_control_w is not None)

    for q in (2, 3, 4, 5):
        F, pts, lines, incident = projective_plane(q)
        n = q * q + q + 1
        N, adj, edges = build_doubled_graph(q, incident)
        masks = adj_to_masks(adj, N)
        # 1) exhaustive C5 count
        c5_count, c5_witness = count_c5_and_witness(adj, masks, N, True)
        zero_c5 = (c5_count == 0)
        # 2) triangles and edge coverage
        tri_count, covered, uncovered = triangle_stats(adj, masks, N, edges)
        all_edges_in_triangles = (covered == len(edges) and len(uncovered) == 0)
        # 3) exhaustive mutation controls: every added point-point edge and
        #    every added line-line edge creates a C5.
        point_mut_total = 0
        point_mut_valid_c5 = 0
        line_mut_total = 0
        line_mut_valid_c5 = 0
        point_mut_witness_ok = 0
        line_mut_witness_ok = 0
        for i in range(n):
            for j in range(i + 1, n):
                # point-point mutation (both original points, same side)
                point_mut_total += 1
                u, v = i, j
                assert v not in adj[u]
                # constructed witness: u-v-ell1-q-m-u
                ell1 = None
                for lj in range(n):
                    if incident[v][lj] and not incident[u][lj]:
                        ell1 = lj
                        break
                assert ell1 is not None
                qpt = None
                for r in range(n):
                    if incident[r][ell1] and r != v:
                        qpt = r
                        break
                assert qpt is not None
                mline = None
                for lj in range(n):
                    if incident[qpt][lj] and incident[u][lj]:
                        mline = lj
                        break
                assert mline is not None
                w = [u, v, n + ell1, qpt, n + mline]
                # verify all 5 consecutive edges: u-v (new), v-ell1, ell1-qpt,
                # qpt-mline, mline-u; and vertices distinct
                if len(set(w)) == 5:
                    okw = True
                    for k in range(5):
                        a1, b1 = w[k], w[(k + 1) % 5]
                        if k == 0:
                            # new edge u-v: both are original points, never
                            # adjacent in the unmutated graph
                            if v in adj[u]:
                                okw = False
                            continue
                        if b1 not in adj[a1] and a1 not in adj[b1]:
                            okw = False
                            break
                    if okw:
                        point_mut_witness_ok += 1
                # actual mutated graph check
                adj[u].add(v); adj[v].add(u)
                w2 = find_c5(adj, N)
                adj[u].remove(v); adj[v].remove(u)
                if w2 is not None:
                    point_mut_valid_c5 += 1

                # line-line mutation (original line vertices ids n+i, n+j)
                line_mut_total += 1
                lu, lv = n + i, n + j
                assert lv not in adj[lu]
                # constructed witness: l1-l2-p-m-q-l1 with p on l2\ l1, q on l1\l2
                p = None
                for r in range(n):
                    if incident[r][j] and not incident[r][i]:
                        p = r
                        break
                assert p is not None
                qq = None
                for r in range(n):
                    if incident[r][i] and not incident[r][j]:
                        qq = r
                        break
                assert qq is not None
                mm = None
                for lj in range(n):
                    if incident[p][lj] and incident[qq][lj]:
                        mm = lj
                        break
                assert mm is not None
                wl = [n + i, n + j, p, n + mm, qq]  # actual graph vertex ids
                # edges: l_i-l_j (new), l_j-p, p-m, m-q, q-l_i
                if len(set(wl)) == 5:
                    okwl = True
                    # explicit check via incidence:
                    # edges l_i-l_j (new), l_j-p, p-m, m-q, q-l_i
                    if not (incident[p][j] and incident[p][mm] and
                            incident[qq][mm] and incident[qq][i]):
                        okwl = False
                    if okwl:
                        line_mut_witness_ok += 1
                adj[lu].add(lv); adj[lv].add(lu)
                w3 = find_c5(adj, N)
                adj[lu].remove(lv); adj[lv].remove(lu)
                if w3 is not None:
                    line_mut_valid_c5 += 1
        point_mut_ok = (point_mut_valid_c5 == point_mut_total and
                        point_mut_witness_ok == point_mut_total and
                        point_mut_total == n * (n - 1) // 2)
        line_mut_ok = (line_mut_valid_c5 == line_mut_total and
                       line_mut_witness_ok == line_mut_total and
                       line_mut_total == n * (n - 1) // 2)
        ok = (N == 3 * (q * q + q + 1) and
              len(edges) == (q * q + q + 1) * (2 * q + 3) and
              zero_c5 and all_edges_in_triangles and point_mut_ok and line_mut_ok)
        all_ok &= ok
        rows.append({
            "q": q,
            "field": "F_4 = F_2[x]/(x^2+x+1)" if q == 4 else f"F_{q}",
            "n_points": n, "n_lines": n,
            "N_vertices": N,
            "e_edges": len(edges),
            "e_expected": n * (2 * q + 3),
            "c5_count": c5_count,
            "zero_c5": zero_c5,
            "triangles_count": tri_count,
            "edges_in_triangles": covered,
            "all_edges_in_triangles": all_edges_in_triangles,
            "uncovered_edges_count": len(uncovered),
            "degrees": {
                "point_or_twin_deg": q + 2,
                "line_deg": 2 * q + 2,
                "all_match": (
                    all(len(adj[i]) == q + 2 for i in range(n)) and
                    all(len(adj[n + i]) == 2 * q + 2 for i in range(n)) and
                    all(len(adj[2 * n + i]) == q + 2 for i in range(n))
                ),
            },
            "point_point_mutations": {
                "total_pairs": point_mut_total,
                "create_c5_by_detector": point_mut_valid_c5,
                "explicit_witness_verified": point_mut_witness_ok,
                "passed": point_mut_ok,
            },
            "line_line_mutations": {
                "total_pairs": line_mut_total,
                "create_c5_by_detector": line_mut_valid_c5,
                "explicit_witness_verified": line_mut_witness_ok,
                "passed": line_mut_ok,
            },
            "passed": ok,
        })
    out.update({
        "c5_detector_positive_control": {
            "standalone_c5_count": c5_control_cnt,
            "witness": c5_control_w,
            "passed": c5_detector_ok,
        },
        "rows": rows,
        "passed": all_ok and c5_detector_ok,
    })
    return out


# ===========================================================================
# SECTION 4 -- Shearer two-step bound 2e <= alpha^2 + alpha(Delta+1)
# ===========================================================================

def graph_stats(N, edges):
    adj = [set() for _ in range(N)]
    for u, v in edges:
        assert u != v
        adj[u].add(v)
        adj[v].add(u)
    e = sum(len(adj[i]) for i in range(N)) // 2
    assert e == len(set(tuple(sorted(x)) for x in edges))
    delta = max(len(adj[i]) for i in range(N))
    # exact independence number by brute force (N <= 14 here)
    alpha = 0
    best_mask = 0
    # branch over all masks (N<=14 -> <=16384)
    for mask in range(1 << N):
        bc = mask.bit_count()
        if bc <= alpha:
            continue
        ok = True
        mm = mask
        while mm:
            lsb = mm & -mm
            u = lsb.bit_length() - 1
            mm ^= lsb
            if adj[u]:
                # adjacency mask
                am = 0
                for v in adj[u]:
                    am |= (1 << v)
                if mask & am:
                    ok = False
                    break
        if ok:
            alpha = bc
            best_mask = mask
    return adj, e, delta, alpha, best_mask


def section4_shearer_bound():
    out = {"title": "Shearer two-step bound 2e(G') <= alpha^2 + alpha(Delta+1)"}
    all_ok = True
    case_inputs = []

    # C7
    N = 7
    edges = [(i, (i + 1) % 7) for i in range(7)]
    case_inputs.append(("C7", N, edges))

    # Heawood graph: incidence graph of Fano plane PG(2,2)
    F, pts, lines, incident = projective_plane(2)
    n = 7
    N = 14
    edges = []
    for i in range(n):
        for j in range(n):
            if incident[i][j]:
                edges.append((i, n + j))
    case_inputs.append(("Heawood", N, edges))

    # Complete bipartite K_{a,a}, a=4,5
    for a in (4, 5):
        N = 2 * a
        edges = [(i, a + j) for i in range(a) for j in range(a)]
        case_inputs.append((f"K_{a},{a}", N, edges))

    c7_ok = None
    heawood_girth6 = None
    rows = []
    for name, N, edges in case_inputs:
        adj, e, delta, alpha, best_mask = graph_stats(N, edges)
        lhs = 2 * e
        rhs = alpha * alpha + alpha * (delta + 1)
        ok = lhs <= rhs
        extra = {}
        if name == "C7":
            ok_exact = (N == 7 and e == 7 and delta == 2 and alpha == 3)
            c7_ok = ok_exact
            extra["exact_expected"] = {"N": 7, "e": 7, "Delta": 2, "alpha": 3}
        elif name == "Heawood":
            # verify girth 6: no C3, C4, C5; has C6 (count >0)
            masks = adj_to_masks(adj, N)
            c3 = 0
            for u in range(N):
                for v in adj[u]:
                    if v > u:
                        common = masks[u] & masks[v]
                        if common:
                            c3 += (common & (((1 << N) - 1) ^ ((1 << (v + 1)) - 1))).bit_count()
            # C4 count: for each path u-a-b, common neighbors? use simple count
            c4 = 0
            for u in range(N):
                for v in range(u + 1, N):
                    c = (masks[u] & masks[v]).bit_count()
                    if c >= 2:
                        c4 += c * (c - 1) // 2
            # each C4 counted twice (once per opposite pair)
            c4 //= 2
            c5, _ = count_c5_and_witness(adj, masks, N, True)
            # C6 exists (Heawood is a 6-cycle-containing cage)
            # detect by finding cycle length 6 via BFS/DFS simple
            def has_c6():
                for s in range(N):
                    stack = [(s, [s])]
                    while stack:
                        u, path = stack.pop()
                        if len(path) == 6:
                            if s in adj[u]:
                                return True
                            continue
                        for v in adj[u]:
                            if v not in path:
                                stack.append((v, path + [v]))
                return False
            c6 = has_c6()
            heawood_girth6 = (c3 == 0 and c4 == 0 and c5 == 0 and c6)
            extra.update({
                "c3": c3, "c4": c4, "c5": c5, "has_c6": c6,
                "girth_6_verified": heawood_girth6,
                "N": N, "e_expected": 21})
        elif name.startswith("K_"):
            a = int(name.split(",")[0].split("_")[1])
            ok_exact = (N == 2 * a and e == a * a and delta == a and alpha == a)
            extra["exact_expected"] = {"N": 2 * a, "e": a * a, "Delta": a, "alpha": a}
            ok = ok and ok_exact
        ratio = Fraction(lhs, rhs)
        ok = ok and (name != "C7" or c7_ok) and (name != "Heawood" or heawood_girth6)
        all_ok &= ok
        cases_row = {
            "graph": name,
            "N": N,
            "e": e,
            "Delta": delta,
            "alpha": alpha,
            "alpha_independent_set": [i for i in range(N) if (best_mask >> i) & 1],
            "two_e": lhs,
            "alpha_sq_plus_alpha_Delta_plus_1": rhs,
            "slack_rhs_minus_lhs": rhs - lhs,
            "ratio_num_den": frac_ratio_str(lhs, rhs),
            "ratio_decimal": float(ratio),
            "two_e_over_alpha_sq": float(Fraction(lhs, alpha * alpha)),
            "bound_holds": lhs <= rhs,
            "extra": extra,
            "passed": ok,
        }
        rows.append(cases_row)
    out.update({
        "cases": rows,
        "passed": all_ok,
    })
    return out


# ===========================================================================
# Main
# ===========================================================================

def main():
    t0 = time.perf_counter()
    sections = {}
    sections["section1_adaptive_game"] = section1_adaptive_game()
    sections["section2_sphere_packing"] = section2_sphere_packing_ceiling()
    sections["section3_projective_planes"] = section3_projective_planes()
    sections["section4_shearer"] = section4_shearer_bound()
    all_passed = all(sec.get("passed", False) for sec in sections.values())
    elapsed = time.perf_counter() - t0
    report = {
        "script": "problems/0554/checks/verify_barriers.py",
        "all_passed": all_passed,
        "elapsed_s": elapsed,
        "sections": sections,
    }
    out_path = None
    if len(sys.argv) >= 3 and sys.argv[1] == "--json":
        out_path = sys.argv[2]
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(report, f, ensure_ascii=False, indent=2, sort_keys=False)
            f.write("\n")

    # compact stdout summary
    print("all_passed=%s" % all_passed)
    s1 = sections["section1_adaptive_game"]
    for r in s1["rows"]:
        print("  S1 j=%d d=%d: pairs=%d max_hits=%d <= bound=%d < total=%d [%s]" % (
            r["j"], r["d"], r["num_strategy_pairs_checked"], r["max_hits_found"],
            r["bound_2d_j_pow_2d_minus_1"], r["total_pairs_j_pow_2d"],
            "OK" if r["passed"] else "FAIL"))
    print("  S1 positive j=2,d=1 wins_all=%s; full_tree max=%d ok=%s" % (
        s1["positive_control_j2_d1"]["passed"],
        s1["full_tree_control_j2_d1"]["max_hits_found"],
        s1["full_tree_control_j2_d1"]["passed"]))
    s2 = sections["section2_sphere_packing"]
    print("  S2 k0=%d analytic_steps=%s" % (s2["k0"], s2["analytic_steps"]["passed"]))
    for kr in s2["k_results"]:
        print("  S2 k=%-10d configs=%-5d best_headroom=%.3g passed=%s" % (
            kr["k"], kr["num_configs_checked"], kr["global_min_headroom"], kr["passed"]))
    s3 = sections["section3_projective_planes"]
    for r in s3["rows"]:
        print("  S3 q=%d N=%d e=%d C5=%d covered=%d/%d mut_pt=%d/%d mut_ln=%d/%d [%s]" % (
            r["q"], r["N_vertices"], r["e_edges"], r["c5_count"],
            r["edges_in_triangles"], r["e_edges"],
            r["point_point_mutations"]["create_c5_by_detector"], r["point_point_mutations"]["total_pairs"],
            r["line_line_mutations"]["create_c5_by_detector"], r["line_line_mutations"]["total_pairs"],
            "OK" if r["passed"] else "FAIL"))
    s4 = sections["section4_shearer"]
    for r in s4["cases"]:
        print("  S4 %-8s N=%d e=%d Delta=%d alpha=%d 2e=%d <= %d ratio=%s [%s]" % (
            r["graph"], r["N"], r["e"], r["Delta"], r["alpha"], r["two_e"],
            r["alpha_sq_plus_alpha_Delta_plus_1"], r["ratio_num_den"],
            "OK" if r["passed"] else "FAIL"))
    if out_path:
        print("report=%s" % out_path)
    print("elapsed_s=%.3f" % elapsed)
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
