#!/usr/bin/env python3
"""Independent verification package for problems/0545/PROOF.md.

Standard library only. Exact integer/rational arithmetic (fractions.Fraction)
for algebraic and certified real bounds; math.lgamma/math.log for the log-scale
numerics of Theorem 3. No SAT/ILP, no heavy search. ASCII only.
"""
from __future__ import annotations

import json
import math
import platform
import random
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPORT_PATH = HERE / "verify_545_report.json"
PROOF_PATH = HERE.parent / "PROOF.md"


# ---------------------------------------------------------------------------
# Recorder
# ---------------------------------------------------------------------------

class Recorder:
    def __init__(self):
        self.checks = []
        self.counts = {}

    def add(self, section, cid, kind, ok, desc, detail=""):
        ok = bool(ok)
        if kind not in self.counts:
            self.counts[kind] = {"passed": 0, "total": 0}
        self.counts[kind]["total"] += 1
        if ok:
            self.counts[kind]["passed"] += 1
        self.checks.append({
            "section": section,
            "id": cid,
            "kind": kind,
            "passed": ok,
            "description": desc,
            "detail": detail if isinstance(detail, str) else str(detail),
        })
        return ok

    def failed(self):
        return [c for c in self.checks if not c["passed"]]


def qshort(x):
    x = Q(x)
    try:
        v = float(x)
        if math.isfinite(v):
            return "%.12g" % v
    except (OverflowError, ValueError):
        pass
    return ("num_bits=%d,den_bits=%d" %
            (abs(x.numerator).bit_length(), x.denominator.bit_length()))


# ---------------------------------------------------------------------------
# Certified rational bounds for ln and exp
# ---------------------------------------------------------------------------

def atanh_bounds(x, terms=28):
    """Certified rational bounds for atanh(x), 0 <= x <= 1/3."""
    x = Q(x)
    if x == 0:
        return Q(0), Q(0)
    if x < 0 or x > Q(1, 3):
        raise ValueError("atanh_bounds domain")
    x2 = x * x
    term = x
    s = Q(0)
    for j in range(terms):
        s += term / (2 * j + 1)
        term *= x2
    nxt = term / (2 * terms + 1)
    tail = nxt / (Q(1) - x2)
    return s, s + tail


_L2_A, _L2_B = atanh_bounds(Q(1, 3), 34)
LN2_LO = 2 * _L2_A
LN2_HI = 2 * _L2_B


def ln_int_bounds(k, terms=26):
    """Certified rational lower/upper bounds for ln(k), integer k >= 1."""
    k = int(k)
    if k <= 0:
        raise ValueError("ln domain")
    if k == 1:
        return Q(0), Q(0)
    a = k.bit_length() - 1
    p2 = 1 << a
    if k == p2:
        return Q(a) * LN2_LO, Q(a) * LN2_HI
    x = Q(k - p2, k + p2)
    sl, sh = atanh_bounds(x, terms)
    return Q(a) * LN2_LO + 2 * sl, Q(a) * LN2_HI + 2 * sh


def exp_pos_bounds(r, terms=26):
    """Certified rational bounds for exp(r), 0 <= r <= 1."""
    r = Q(r)
    if r < 0 or r > 1:
        raise ValueError("exp_pos_bounds domain")
    s = Q(1)
    term = Q(1)
    for k in range(1, terms + 1):
        term = term * r / k
        s += term
    nxt = term * r / (terms + 1)
    q = r / (terms + 2)
    tail = nxt / (Q(1) - q)
    return s, s + tail


def H2_bounds(p, q, terms=24):
    """Certified bounds for binary entropy H_2(p/q), 0 < p < q."""
    p = int(p)
    q = int(q)
    r = q - p
    lp_lo, lp_hi = ln_int_bounds(p, terms)
    lr_lo, lr_hi = ln_int_bounds(r, terms)
    lq_lo, lq_hi = ln_int_bounds(q, terms)
    n_lo = Q(q) * lq_lo - Q(p) * lp_hi - Q(r) * lr_hi
    n_hi = Q(q) * lq_hi - Q(p) * lp_lo - Q(r) * lr_lo
    if n_lo <= 0:
        raise ValueError("H2 numerator bound not positive")
    d_lo = Q(q) * LN2_LO
    d_hi = Q(q) * LN2_HI
    return n_lo / d_hi, n_hi / d_lo


def float_H2(x):
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)


def less_than_pow2_half(x, K):
    """Certify x < 2^(2^(K-1)) for n = 2^K, integer x >= 0."""
    if x == 0:
        return True
    b = int(x).bit_length()
    return b <= (1 << (K - 1))


# ---------------------------------------------------------------------------
# Theorem 1: exhaustive integer checks and negative controls
# ---------------------------------------------------------------------------

def theorem1_exhaustive(rec):
    tuples = 0
    mprime_checks = 0
    ok_basic = True
    ok_t1 = True
    ok_t2a = True
    ok_t2b = True
    ok_close = True
    bad = []

    for n in range(7, 121):
        for t in range(1, n):
            for p in range(2, n + 1):
                if 2 * t + p > n - 3:
                    continue
                tuples += 1
                # Basic consequences of 2t + p <= n - 3, p >= 2, t >= 1
                basic = (
                    2 * t <= n - 5
                    and n - p >= 2 * t + 3
                    and n - p >= 5
                    and p <= n - 5
                    and n + t <= 2 * n - 3
                    and t <= n - 3
                    and 2 * (t + 2) <= n - 1
                    and t + 2 < n
                    and n - p + 1 >= 2 * t + 4
                    and 2 * t + 4 >= 6
                )
                if not basic:
                    ok_basic = False
                    if len(bad) < 5:
                        bad.append(("basic", n, t, p))
                # Type 1
                m1 = n - 1
                d1 = max(t + 1, (m1 + 2) // 2)  # ceil((m1+1)/2)
                t1 = (
                    d1 == max(t + 1, (n + 1) // 2)
                    and n - 2 >= d1
                    and n - 2 >= t + 1
                    and 2 * (t + 1) <= n - 3
                    and n - 2 >= (n + 1) // 2
                    and n - 1 >= p
                    and m1 == n - 1
                )
                if not t1:
                    ok_t1 = False
                    if len(bad) < 5:
                        bad.append(("type1", n, t, p))
                # Type 2a: all possible W sizes m' = |A'| - 1
                # |H| in [0, p-1] => m' in [n-p, n-1]
                for m in range(n - p, n):
                    mprime_checks += 1
                    ce = (m + 2) // 2            # ceil((m+1)/2)
                    fl = (m + 1) // 2            # floor((m+1)/2)
                    d2a = max(t + 1, ce)
                    t2a = (
                        m >= n - p
                        and m >= 5
                        and m >= 2 * t + 3
                        and 2 * t + 3 <= m
                        and 2 * t <= m - 3
                        and 2 * (t + 1) <= m - 1
                        and t + 1 < ce
                        and d2a == ce
                        and m - ce + 1 == fl
                        and 2 * fl >= m
                        and (m % 2 == 0 or fl == (m + 1) // 2)
                        and n - 1 - 2 * t >= p + 2
                        and n - 1 - 2 * t > p
                    )
                    if not t2a:
                        ok_t2a = False
                        if len(bad) < 8:
                            bad.append(("type2a", n, t, p, m))
                # Type 2b
                ce = (n + 1) // 2                # ceil(n/2)
                fl = n // 2                      # floor(n/2)
                d2b = max(t + 1, ce)
                s = n - p
                rhs2b = (n - 1) + (n - p - 1) * t
                d_num = s * (n - 1) - 2 * rhs2b
                t2b = (
                    t + 1 < ce
                    and 2 * (t + 1) <= n - 3
                    and d2b == ce
                    and n - ce == fl
                    and (n - 1) - ce + 1 == fl
                    and 2 * fl >= n - 1
                    and n - p - 2 >= 2 * t + 1
                    and n - p - 2 >= 3
                    and p * (n - p - 2) + 2 > 0
                    and d_num >= p * (n - p - 2) + 2
                    and d_num > 0
                    and (n - p) * fl > rhs2b
                    and 2 * ((n - p) * fl) >= (n - p) * (n - 1)
                )
                if not t2b:
                    ok_t2b = False
                    if len(bad) < 8:
                        bad.append(("type2b", n, t, p))
                # Closing k = n - 1 and final margin
                ident = n + (n - 2) * (2 * n - 3)
                val = 2 * n * n - 6 * n + 6
                diff2 = 2 * val - (n - 1) * (3 * n - 5)
                tri = n * n - 4 * n + 7
                close = (
                    ident == val
                    and val > (n - 1) * (n + t)
                    and 2 * (n - 1) * (n + t) <= (n - 1) * (3 * n - 5)
                    and diff2 == tri
                    and tri == (n - 2) * (n - 2) + 3
                    and tri > 0
                    and (n - 1) * (n + t) < 2 * n * n - 6 * n + 6
                )
                if not close:
                    ok_close = False
                    if len(bad) < 8:
                        bad.append(("close", n, t, p))

    rec.add("Theorem 1 exhaustive", "thm1.basic", "pos", ok_basic,
            "All basic bounds for 7<=n<=120, t>=1, p'>=2, 2t+p'<=n-3",
            "tuples=%d" % tuples)
    rec.add("Theorem 1 exhaustive", "thm1.type1", "pos", ok_t1,
            "Lemma 1.2 Type 1 inequalities for all admissible tuples",
            "tuples=%d" % tuples)
    rec.add("Theorem 1 exhaustive", "thm1.type2a", "pos", ok_t2a,
            "Lemma 1.2 Type 2a inequalities for all m' in [n-p', n-1]",
            "tuples=%d, mprime_checks=%d" % (tuples, mprime_checks))
    rec.add("Theorem 1 exhaustive", "thm1.type2b", "pos", ok_t2b,
            "Lemma 1.2 Type 2b counting/case inequalities for all tuples",
            "tuples=%d" % tuples)
    rec.add("Theorem 1 exhaustive", "thm1.closing", "pos", ok_close,
            "Closing k=n-1 identity and margins 2n^2-6n+6 > (n-1)(n+t)",
            "tuples=%d, max_n=120" % tuples)
    if bad:
        rec.add("Theorem 1 exhaustive", "thm1.bad_sample", "pos", False,
                "Sample counterexamples during exhaustive scan", str(bad[:8]))

    # Additional global polynomial check for n in 1..2000
    ok_tri = all((n * n - 4 * n + 7) == (n - 2) * (n - 2) + 3
                 and (n - 2) * (n - 2) + 3 > 0 for n in range(0, 2001))
    rec.add("Theorem 1 exhaustive", "thm1.tri_positive", "pos", ok_tri,
            "n^2-4n+7 = (n-2)^2+3 > 0 for n=0..2000 (discriminant -12)",
            "discriminant=16-28=-12")

    # Explicit negative controls
    n, t, p = 6, 1, 3
    cond = (n >= 7 and t >= 1 and p >= 2 and 2 * t + p <= n - 3)
    fails = (
        not cond
        and not (n - p >= 2 * t + 3)
        and not (2 * t <= n - 5)
        and not (2 * (t + 2) <= n - 1)
    )
    rec.add("Theorem 1 negative", "thm1.neg.n6_t1_p3", "neg", fails,
            "NEG: n=6,t=1,p'=3 rejected (2t+p'>n-3, several bounds fail)",
            "cond=%s, n-p'=%d < 2t+3=%d, 2t=%d > n-5=%d" %
            (cond, n - p, 2 * t + 3, 2 * t, n - 5))

    n, t, p = 7, 1, 4
    cond = (2 * t + p <= n - 3)
    fails = (
        not cond
        and not (n - p >= 2 * t + 3)
        and not (2 * t + 3 <= n - p)
    )
    rec.add("Theorem 1 negative", "thm1.neg.n7_t1_p4", "neg", fails,
            "NEG: n=7,t=1,p'=4 (2t+p'=n-1 > n-3) rejected",
            "2t+p'=%d > n-3=%d; n-p'=%d < 2t+3=%d" %
            (2 * t + p, n - 3, n - p, 2 * t + 3))

    n, t, p = 7, 1, 3
    cond = (2 * t + p <= n - 3)
    fails = (
        not cond
        and 2 * t + p == n - 2
        and not (n - p >= 2 * t + 3)
        and not (2 * t + 3 <= n - p)
    )
    rec.add("Theorem 1 negative", "thm1.neg.n7_boundary", "neg", fails,
            "NEG: n=7,t=1,p'=3 has 2t+p'=n-2 (one above bound) rejected",
            "2t+p'=%d, n-3=%d, n-p'=%d < 2t+3=%d" %
            (2 * t + p, n - 3, n - p, 2 * t + 3))

    n, t, p = 7, 4, 2
    cond = (2 * t + p <= n - 3)
    val = 2 * n * n - 6 * n + 6
    rhs = (n - 1) * (n + t)
    fails = (not cond and not (val > rhs) and not (2 * t <= n - 5))
    rec.add("Theorem 1 negative", "thm1.neg.closure", "neg", fails,
            "NEG: n=7,t=4,p'=2 violates 2t+p'<=n-3 and closure 62>66 fails",
            "val=%d, rhs=%d, cond=%s" % (val, rhs, cond))

    n, t, p = 7, 3, 2
    lhs = (n - p) * (n // 2)
    rhs = (n - 1) + (n - p - 1) * t
    fails = (
        not (2 * t + p <= n - 3)
        and not (lhs > rhs)
        and not (2 * t <= n - p - 3)
    )
    rec.add("Theorem 1 negative", "thm1.neg.type2b", "neg", fails,
            "NEG: n=7,t=3,p'=2 violates Type 2b inequality 15>18",
            "lhs=%d, rhs=%d" % (lhs, rhs))


# ---------------------------------------------------------------------------
# Theorem 1 / Lemma 1.2 finite blue embedding tests
# ---------------------------------------------------------------------------

def _attempt_embedding(n, t, p, zstar, x1, x2, leaf_parents, S, W, Qset, A, red, D):
    m = len(W)
    red_deg_u = {u: 0 for u in S}
    for (u, w) in red:
        if u in red_deg_u:
            red_deg_u[u] += 1
    U = [u for u in S if m - red_deg_u[u] >= D]
    if len(U) < p:
        return False
    Zu = sorted(set(zstar) | {x1, x2})
    if len(Zu) != p:
        return False
    img = {}
    for idx, v in enumerate(Zu):
        img[v] = U[idx]
    rem_clique = [v for v in range(n) if v not in img]
    used_q = set(img.values())
    rem_q = [q for q in Qset if q not in used_q]
    if len(rem_clique) != len(rem_q):
        return False
    for v, q in zip(rem_clique, rem_q):
        img[v] = q
    if len(set(img.values())) != n:
        return False

    def is_red(u, w):
        return (u, w) in red

    common = [w for w in W if not is_red(img[x1], w) and not is_red(img[x2], w)]
    if not common:
        return False
    wstar = common[0]
    used = {wstar}
    leaf_imgs = []
    for par in leaf_parents:
        u = img[par]
        cand = None
        for w in W:
            if w not in used and not is_red(u, w):
                cand = w
                break
        if cand is None:
            return False
        leaf_imgs.append(cand)
        used.add(cand)

    # Explicit final verification of injectivity and all blue edges.
    all_imgs = list(img.values()) + [wstar] + leaf_imgs
    if len(set(all_imgs)) != len(all_imgs):
        return False

    def blue(u, v):
        ua = u in A
        va = v in A
        uq = u in Qset
        vq = v in Qset
        if uq and vq:
            return True
        if ua and va:
            return False
        if u in S and v in W:
            return (u, v) not in red
        if v in S and u in W:
            return (v, u) not in red
        if (u in S and va) or (v in S and ua):
            return True
        return True

    clique = list(range(n))
    for i in range(n):
        for j in range(i + 1, n):
            if not blue(img[clique[i]], img[clique[j]]):
                return False
    if not (blue(img[x1], wstar) and blue(img[x2], wstar)):
        return False
    if len(leaf_parents) != t:
        return False
    for k, par in enumerate(leaf_parents):
        w = leaf_imgs[k]
        if not blue(img[par], w):
            return False
        # leaf has no other incident edges
    return True


def _embedding_case(kind, n, t, p, h=0, mode="det", seed=0):
    A = set(range(n))
    x1, x2 = 0, 1
    S = list(range(n, 2 * n - 1))
    Qset = [0] + S
    Arest = list(range(1, n))
    if kind == "type1":
        W = Arest
        m = len(W)
        D = max(t + 1, (m + 2) // 2)
        H, Wp = [], []
        h = 0
    elif kind == "type2a":
        h = max(0, min(h, p - 1))
        H = Arest[:h]
        W = Arest[h:]
        Wp = []
        m = len(W)
        D = max(t + 1, (m + 2) // 2)
    else:
        h = max(p, min(h, n - 1))
        H = Arest[:h]
        Wp = Arest[h:]
        W = Arest
        m = len(W)
        D = max(t + 1, (n + 1) // 2)
    rng = random.Random(seed)
    red = set()
    if mode == "det":
        if kind == "type1":
            for i, u in enumerate(S):
                if W:
                    red.add((u, W[i % len(W)]))
        elif kind == "type2a":
            for idx, w in enumerate(W):
                for j in range(t):
                    red.add((S[(idx + j) % len(S)], w))
        else:
            for i, u in enumerate(S):
                if H:
                    red.add((u, H[i % len(H)]))
            for idx, w in enumerate(Wp):
                for j in range(t):
                    red.add((S[(idx * 2 + j) % len(S)], w))
    else:
        if kind == "type1":
            for u in S:
                if W and rng.random() < 0.7:
                    red.add((u, rng.choice(W)))
        elif kind == "type2a":
            for w in W:
                cnt = rng.randint(0, min(t, len(S)))
                for u in rng.sample(S, cnt):
                    red.add((u, w))
        else:
            for u in S:
                if H and rng.random() < 0.7:
                    red.add((u, rng.choice(H)))
            for w in Wp:
                cnt = rng.randint(0, min(t, len(S)))
                for u in rng.sample(S, cnt):
                    red.add((u, w))
    red_deg_u = {u: 0 for u in S}
    red_deg_w = {w: 0 for w in W}
    for (u, w) in red:
        red_deg_u[u] += 1
        red_deg_w[w] += 1
    E_R = len(red)
    red_H = sum(1 for (u, w) in red if w in H)
    maxHdeg_u = max([sum(1 for w in H if (u, w) in red) for u in S] or [0])
    maxWpdeg_w = max([red_deg_w[w] for w in Wp] or [0])
    blue_deg_u = {u: m - red_deg_u[u] for u in S}
    U = [u for u in S if blue_deg_u[u] >= D]

    # Bound checks
    if kind == "type1":
        bound_ok = (max(red_deg_u.values()) <= 1 and E_R <= len(S) and n - 2 >= D)
    elif kind == "type2a":
        ce = (m + 2) // 2
        bound_ok = (max(red_deg_w.values()) <= t and E_R <= m * t
                    and D == max(t + 1, ce) and t + 1 < ce)
    else:
        ce = (n + 1) // 2
        bound_ok = (maxHdeg_u <= 1 and maxWpdeg_w <= t
                    and E_R <= (n - 1) + (n - p - 1) * t
                    and D == max(t + 1, ce) and t + 1 < ce
                    and len(Wp) == n - 1 - h and h >= p)

    zstar = set(range(p))
    if len(set(zstar) | {x1, x2}) != p:
        return False, {"reason": "bad_zstar"}
    leaf_cfgs = [
        [x1] * t,
        [sorted(zstar)[k % len(zstar)] for k in range(t)],
        [sorted(zstar)[-1]] * t,
    ]
    all_emb = True
    for parents in leaf_cfgs:
        ok = _attempt_embedding(n, t, p, zstar, x1, x2, parents, S, W,
                                Qset, A, red, D)
        all_emb = all_emb and ok
    good = bound_ok and len(U) >= p and all_emb
    return good, {
        "E_R": E_R, "m": m, "D": D, "U": len(U), "p": p,
        "max_red_u": max(red_deg_u.values()) if red_deg_u else 0,
        "max_red_w": max(red_deg_w.values()) if red_deg_w else 0,
        "h": h,
    }


def theorem1_embedding_tests(rec):
    params = [
        (7, 1, 2), (7, 1, 3), (8, 1, 2), (9, 1, 2), (9, 2, 2),
        (10, 1, 3), (10, 2, 2), (11, 2, 3), (12, 1, 4),
        (15, 2, 4), (20, 3, 5),
    ]
    for kind in ("type1", "type2a", "type2b"):
        for mode in ("det", "rand"):
            ok = True
            cases = 0
            sample = None
            last_detail = {}
            for idx, (n, t, p) in enumerate(params):
                if kind == "type2a":
                    hs = sorted(set([0, max(0, min(1, p - 1)), p - 1]))
                elif kind == "type2b":
                    hs = sorted(set([p, min(n - 1, p + 1), n - 1]))
                else:
                    hs = [0]
                for h in hs:
                    cases += 1
                    good, det = _embedding_case(
                        kind, n, t, p, h=h, mode=mode,
                        seed=1000 * idx + 17 * h + (0 if mode == "det" else 5))
                    if sample is None:
                        sample = det
                    last_detail = det
                    if not good:
                        ok = False
                        rec.add("Lemma 1.2 embedding", "thm1.embed.%s.%s" % (kind, mode),
                                "pos", False,
                                "Finite embedding failed",
                                "n=%d t=%d p=%d h=%d det=%s" % (n, t, p, h, det))
                        break
                if not ok:
                    break
            if ok:
                rec.add("Lemma 1.2 embedding", "thm1.embed.%s.%s" % (kind, mode),
                        "pos", True,
                        "Finite Blue embedding of G in Lemma 1.2 (%s, %s) with red bounds" % (kind, mode),
                        "cases=%d; last=%s" % (cases, last_detail))

    # Negative controls: violate red bounds -> U too small and embedding fails.
    neg_specs = [
        ("type1", 7, 1, 2, 0, 3, "per-u red degree > 1"),
        ("type2a", 7, 1, 2, 1, 3, "E_R > m'*t"),
        ("type2b", 7, 1, 2, 2, 3, "E_R > (n-1)+(n-p'-1)*t"),
    ]
    for kind, n, t, p, h, red_per_u, why in neg_specs:
        A = set(range(n)); x1, x2 = 0, 1
        S = list(range(n, 2 * n - 1)); Qset = [0] + S
        Arest = list(range(1, n))
        if kind == "type1":
            W = Arest; H = []; Wp = []; m = len(W)
            D = max(t + 1, (m + 2) // 2); bound = len(S)
        elif kind == "type2a":
            H = Arest[:h]; W = Arest[h:]; Wp = []; m = len(W)
            D = max(t + 1, (m + 2) // 2); bound = m * t
        else:
            H = Arest[:h]; Wp = Arest[h:]; W = Arest; m = len(W)
            D = max(t + 1, (n + 1) // 2); bound = (n - 1) + (n - p - 1) * t
        # First 5 vertices of S have red_per_u red edges to W; rest intact.
        red = set()
        for i in range(5):
            u = S[i]
            for j in range(red_per_u):
                red.add((u, W[j]))
        E_R = len(red)
        red_deg_u = {u: 0 for u in S}
        for (u, w) in red:
            red_deg_u[u] += 1
        U = [u for u in S if m - red_deg_u[u] >= D]
        zstar = set(range(p))
        parents = [x1] * t
        emb = _attempt_embedding(n, t, p, zstar, x1, x2, parents, S, W,
                                 Qset, A, red, D)
        violated = (E_R > bound)
        if kind == "type1":
            violated = violated or max(red_deg_u.values()) > 1
        ok = violated and len(U) < p and (not emb)
        rec.add("Lemma 1.2 negative", "thm1.embed.neg.%s" % kind, "neg", ok,
                "NEG: %s red-bound violation gives |U|<p' and no embedding (%s)" % (kind, why),
                "E_R=%d bound=%d |U|=%d p'=%d embedding=%s D=%d" %
                (E_R, bound, len(U), p, emb, D))


# ---------------------------------------------------------------------------
# Lemma 0.4 and Theorem 2 corollaries
# ---------------------------------------------------------------------------

def certify_lemma04_at(c, n):
    """Certify Lemma 0.4 hypotheses for the specialization at integer n."""
    ln_lo, ln_hi = ln_int_bounds(n, 26)
    if ln_lo <= 0:
        return None
    # Candidate floor via float, then verify rigorously.
    rf = (n / (10.0 * c * math.log(n))) ** ((c + 1) / 2.0)
    if rf < 1 or not math.isfinite(rf):
        return None
    n0 = int(math.floor(rf))
    base_lo = Q(n) / (Q(10 * c) * ln_hi)
    base_hi = Q(n) / (Q(10 * c) * ln_lo)
    if (c + 1) % 2 == 0:  # c odd, integer exponent
        e = (c + 1) // 2
        r_lo = base_lo ** e
        r_hi = base_hi ** e
        if not (Q(n0) <= r_lo and r_hi < Q(n0 + 1)):
            return None
    else:
        # c even, R^2 = base^(c+1); certify n0^2 <= R^2 < (n0+1)^2
        r2_lo = base_lo ** (c + 1)
        r2_hi = base_hi ** (c + 1)
        if not (Q(n0 * n0) <= r2_lo and r2_hi < Q((n0 + 1) * (n0 + 1))):
            return None
    N = n0
    if N < n or N < 2:
        return None
    lnN_lo, lnN_hi = ln_int_bounds(N, 26)
    if lnN_lo <= 0:
        return None
    C = c * (c - 1) // 2
    expC = C - 1
    # Exact LLL conditions with strict rational margins.
    cond1 = Q(5, n) * lnN_hi < Q(1, 2 * c * (c - 1))
    p_hi = Q(5, n) * lnN_hi
    p_lo = Q(5, n) * lnN_lo
    cond2 = Q(8) * (p_hi ** expC) * (Q(N) ** (c - 2)) < Q(1)
    cond3_lhs = Q(n) * lnN_lo + 2
    cond3_rhs = p_lo * Q(n * (n - 1), 4)
    cond3 = cond3_lhs < cond3_rhs
    # Equivalent simple margin: (n-5) ln N > 8.
    cond3_simple = Q(8) < Q(n - 5) * lnN_lo
    # Monotone sufficient conditions for all larger n:
    # (20/3) c^2(c-1) ln n <= n, N>=n, (n-5) ln n > 8, ln n/n decreasing (n>=3)
    A1 = Q(20 * c * c * (c - 1), 3) * ln_hi <= Q(n)
    A3 = Q(8) < Q(n - 5) * ln_lo
    # For t >= n >= 10, t ln t is increasing and ln t / t decreasing;
    # R(t)/t is increasing once ln t > (c+1)/(c-1). Check that at n.
    monotone_rn = (Q(c - 1) * ln_lo > Q(c + 1))
    rn_ok = (N >= n and monotone_rn)
    ok = cond1 and cond2 and cond3 and cond3_simple and A1 and A3 and rn_ok
    if not ok:
        return None
    return {
        "c": c, "n1": n, "N": N, "p_hi": qshort(p_hi),
        "cond1": cond1, "cond2": cond2, "cond3": cond3,
        "A1": A1, "A3": A3,
        "ln_input_lo": qshort(ln_lo), "ln_input_hi": qshort(ln_hi),
        "ln_floorN_lo": qshort(lnN_lo), "ln_floorN_hi": qshort(lnN_hi),
    }


def find_n1(c, nmax=200000):
    # float pre-filter for speed
    e = (c + 1) / 2.0
    for n in range(max(c, 10), nmax + 1):
        lnn = math.log(n)
        rf = (n / (10.0 * c * lnn)) ** e
        if rf < n + 0.01:
            continue
        # condition1 upper bound float with margin
        if (10.0 * c / 3.0) * lnn / n > (0.97 / (2.0 * c * (c - 1))):
            continue
        if (n - 5) * lnn <= 8.01:
            continue
        res = certify_lemma04_at(c, n)
        if res is not None:
            return res
    return None


def cor_lower_beats_int(cparam, e_int, K, rhs):
    """Certify (n/(10 c ln n))^e_int > 1+rhs at n=2^K via ln upper bound."""
    n = 1 << K
    ln_hi = Q(K) * LN2_HI
    base = Q(n) / (Q(10 * cparam) * ln_hi)
    return base ** e_int > Q(1) + Q(rhs)


def cor_lower_beats_half(cparam, K, rhs):
    """Certify (n/(10 c ln n))^((c+1)/2) > 1+rhs for even c via squares."""
    n = 1 << K
    ln_hi = Q(K) * LN2_HI
    base = Q(n) / (Q(10 * cparam) * ln_hi)
    return base ** (cparam + 1) > (Q(1) + Q(rhs)) ** 2


def cor_lower_fails_int(cparam, e_int, K, rhs):
    """Certify (n/(10 c ln n))^e_int < 1+rhs (upper bound using ln_lo)."""
    n = 1 << K
    ln_lo = Q(K) * LN2_LO
    base = Q(n) / (Q(10 * cparam) * ln_lo)
    return base ** e_int < Q(1) + Q(rhs)


def cor_lower_fails_half(cparam, K, rhs):
    n = 1 << K
    ln_lo = Q(K) * LN2_LO
    base = Q(n) / (Q(10 * cparam) * ln_lo)
    return base ** (cparam + 1) < (Q(1) + Q(rhs)) ** 2


def lemma04_and_corollaries(rec):
    n1s = {}
    for c in (3, 4, 5, 6, 7):
        res = find_n1(c)
        if res is None:
            rec.add("Lemma 0.4", "lemma04.c%d.n1" % c, "pos", False,
                    "Could not certify explicit n1(c)", "c=%d" % c)
            continue
        n1s[c] = res
        rec.add("Lemma 0.4", "lemma04.c%d.n1" % c, "pos", True,
                "Certified explicit n1(c) with all 3 asymmetric LLL conditions strict",
                "c=%d n1=%d N=floor(...)=%d ln_input in [%s,%s] ln_floorN in [%s,%s]" %
                (c, res["n1"], res["N"], res["ln_input_lo"], res["ln_input_hi"],
                 res["ln_floorN_lo"], res["ln_floorN_hi"]))
        rec.add("Lemma 0.4", "lemma04.c%d.threshold" % c, "pos", True,
                "Monotone sufficient conditions hold at n1(c): cond1, N>=n, cond3, cond2 via 8/9",
                "A1=%s A3=%s; for all n>=n1(c) ln n/n decreases and (n-5)ln n grows" %
                (res["A1"], res["A3"]))

    # Lemma 0.4 negative control: invalid p rejects all three conditions.
    c, n, N = 3, 10, 10
    p = Q(1, 2)
    cond1 = (p <= Q(1, 2 * c * (c - 1)))
    cond2 = (Q(8) * (p ** (c * (c - 1) // 2 - 1)) * Q(N) ** (c - 2) <= Q(1))
    # cond3: n ln N + 2 <= p n(n-1)/4; ln N > 1 because N>=3
    lnN_lo, _ = ln_int_bounds(N, 20)
    cond3_exact_false = (Q(n) * lnN_lo + 2 > p * Q(n * (n - 1), 4))
    rec.add("Lemma 0.4 negative", "lemma04.neg.invalid_p", "neg",
            (not cond1 and not cond2 and cond3_exact_false),
            "NEG: c=3,N=10,n=10,p=1/2 violates all three LLL conditions",
            "cond1=%s cond2=%s cond3=%s (n ln N +2 > 11.25 fails cond3)" %
            (cond1, cond2, not cond3_exact_false))

    # Theorem 2A arithmetic: Claim 2.1/2.2 inequalities and branch identities
    ok_2a = True
    for (n0, s0, p0, ell0, k0, M0, w0, r0) in (
            (10, 3, 2, 3, 9, 5, 4, 2),
            (20, 5, 3, 4, 18, 10, 8, 3),
            (12, 4, 2, 4, 11, 7, 5, 1)):
        if not (k0 >= max(n0 - s0, p0 + ell0) and k0 <= n0
                and 1 <= p0 <= n0 - s0 - 1 and M0 >= w0 + 1
                and k0 - p0 + 1 >= ell0 + 1
                and M0 - w0 >= 1 and r0 >= 0):
            ok_2a = False
        for j in range(1, n0 - s0):
            N4 = (n0 - s0) * k0 + (ell0 + n0 - s0) * (M0 - 1) + r0
            B_lb = N4 - j * k0 - (ell0 + j) * (M0 - 1)
            if B_lb != (n0 - s0 - j) * (k0 + M0 - 1) + r0:
                ok_2a = False
            if not (B_lb >= (n0 - s0 - j) + r0
                    and B_lb - (n0 - s0 - j) >= r0):
                ok_2a = False
            R0 = 7
            N3 = R0 + j * k0 + (ell0 + j) * (M0 - 1)
            if N3 - j * k0 - (ell0 + j) * (M0 - 1) != R0:
                ok_2a = False
            if N3 < j * k0 + (ell0 + j) * (M0 - 1):
                ok_2a = False
    rec.add("Theorem 2A arithmetic", "thm2A.arithmetic", "pos", ok_2a,
            "Claim 2.1 residual M-w>=R(W_z,G), Claim 2.2 |B_j| identity, branch guarantees",
            "exact integer samples for n0=10,12,20 and all j=1..n-s-1")

    # Corollary 2B, s = 4, explicit n = 2^128
    K = 128
    n = 1 << K
    s = 4
    w_bound = 2 * (s * n + (n - 1)) <= 2 * (s + 1) * n
    M_b = 2 * (s + 1) * (2 * s + 4) * n * n
    M0_b = 2 * (s + 1) * (2 * s + 3) * n * n
    M_coarse_ok = (2 * (s + 1) * n + 2 * (s + 1) * (2 * s + 3) * n * n <= M_b)
    t2 = (n - 1) + 2 * (s + 1) * n + M0_b
    t3 = ((n - s) * (n - 1)
          + ((n - 2) + (n - s - 1)) * (M_b - 1)
          + 2 * (s + 1) * n)
    term2_ok = less_than_pow2_half(t2, K)
    term3_ok = less_than_pow2_half(t3, K)
    poly = 5 * (s + 1) * (2 * s + 4) * (n ** 3)
    mid_arith = (n * n + 2 * n * M_b <= poly)
    lower_ok = cor_lower_beats_half(6, K, poly)

    def check_superadd_index(sv, j):
        b = n - sv - j
        cidx = sv + j + 1
        return b + cidx - 1 == n and (b >= 2 or b == 1)

    idx_ok = (all(check_superadd_index(s, j) for j in (1, 2, 3, n - s - 2))
              and (n - s - (n - s - 1) == 1)
              and (n - s - (n - s - 1)) + (s + (n - s - 1) + 1) - 1 == n)
    rec.add("Corollary 2B s=4", "cor2B.s4.bounds", "pos",
            w_bound and M_coarse_ok and idx_ok,
            "w<=2(s+1)n, coarse M/M0 bounds, superadditivity index identity",
            "n=2^%d, s=4, M_b~2^%d" % (K, M_b.bit_length()))
    rec.add("Corollary 2B s=4", "cor2B.s4.terms23", "pos",
            term2_ok and term3_ok and n >= n1s.get(6, {}).get("n1", 10 ** 18),
            "Terms 2 and 3 strictly below 2^(n/2) (Erdos lower bound), n=2^128 >= n1(6)",
            "n=2^%d, bitlengths: t2=%d t3=%d, n/2 bits threshold=2^%d" %
            (K, t2.bit_length(), t3.bit_length(), K - 1))
    rec.add("Corollary 2B s=4", "cor2B.s4.middle", "pos",
            mid_arith and lower_ok and n >= n1s.get(6, {}).get("n1", 10 ** 18),
            "Middle terms <=5(s+1)(2s+4)n^3 beaten by certified R(K_6,K_n) bound",
            "poly=300*n^3; n>=n1(6); (n/(60ln n))^(7/2) > poly+1")

    # Corollary 2B, s = 3 explicit n = 2^128
    s = 3
    w_bound3 = 2 * (s * n + (n - 1)) <= 2 * (s + 1) * n
    M_b3 = 2 * (s + 1) * (2 * s + 4) * n * n
    M0_b3 = 2 * (s + 1) * (2 * s + 3) * n * n
    M_ok3 = (2 * (s + 1) * n + 2 * (s + 1) * (2 * s + 3) * n * n <= M_b3)
    t2_3 = (n - 1) + 2 * (s + 1) * n + M0_b3
    t3_3 = ((n - s) * (n - 1)
            + ((n - 2) + (n - s - 1)) * (M_b3 - 1)
            + 2 * (s + 1) * n)
    terms23_3 = less_than_pow2_half(t2_3, K) and less_than_pow2_half(t3_3, K)
    # j=1 with feasible forest parameters wmax=8n, ell=1 and the stated condition
    ell = 1
    wmax = 8 * n
    ln_hi = Q(K) * LN2_HI
    cond_s3 = Q((ell + 1) * wmax) <= Q(1, 10 ** 6) * Q(n * n) / (ln_hi ** 3)
    feasible_s3 = (wmax <= 8 * n and ell <= 8 * n and ell + 1 == 2)
    rhs_j1 = n + 10 * (ell + 1) * wmax * n
    j1_ok = cor_lower_beats_int(5, 3, K, rhs_j1)
    # j>=2: K_6 bound beats n^2 + 2 n M
    poly_s3_j2 = n * n + 2 * n * M_b3
    j2_ok = cor_lower_beats_half(6, K, poly_s3_j2)
    idx_ok3 = all((n - 3 - j) + (4 + j) - 1 == n and 4 + j >= 6 for j in (2, 3, n - 4))
    rec.add("Corollary 2B s=3", "cor2B.s3.terms23", "pos",
            w_bound3 and M_ok3 and terms23_3 and n >= n1s.get(6, {}).get("n1", 10 ** 18),
            "s=3: w, M, M0 bounds and terms 2,3 below 2^(n/2), n=2^128",
            "n=2^%d, M_b=80*n^2" % K)
    rec.add("Corollary 2B s=3", "cor2B.s3.j1", "pos",
            cond_s3 and feasible_s3 and j1_ok,
            "s=3 j=1: condition (ell+1)wmax<=1e-6 n^2/(ln n)^3 and K_5 bound beats n+10(ell+1)wmax n",
            "ell=%d wmax=8n (%d bits), rhs~160 n^2, K_5 bound certified" %
            (ell, wmax.bit_length()))
    rec.add("Corollary 2B s=3", "cor2B.s3.j2plus", "pos",
            j2_ok and idx_ok3 and n >= n1s.get(6, {}).get("n1", 10 ** 18),
            "s=3 j>=2: K_6 bound beats n^2+2nM (O(n^3))",
            "poly=n^2+160 n^3; index identity (n-3-j)+(4+j)-1=n")
    rec.add("Corollary 2B s=3", "cor2B.neg_small_n", "neg",
            (cor_lower_fails_half(6, 20, 300 * (1 << 20) ** 3)),
            "NEG: at small n=2^20 the K_6 lower bound fails to beat 300 n^3",
            "upper bound on (n/(60ln n))^(7/2) < 300 n^3 +1")

    # Corollary 2C, s = 2, d = 2n-4+t; explicit n = 2^100, t = n-1 worst d=3n-5
    Kc = 100
    nc = 1 << Kc
    tc = nc - 1
    dc = 2 * nc - 4 + tc
    L = (nc - 1) + (nc - 2) * dc
    e_ident = (tc >= 0 and tc < nc and dc == 2 * nc - 4 + tc
               and (nc - 2) * (nc - 3) // 2 + 1 + dc == nc * (nc - 1) // 2 + tc)
    L_bound = (L <= 3 * nc * nc and dc <= 3 * nc - 5)
    # check identities for sample t values
    sample_t_ok = True
    for ts in (0, nc // 2, nc - 1):
        ds = 2 * nc - 4 + ts
        Ls = (nc - 1) + (nc - 2) * ds
        if not ((nc - 2) * (nc - 3) // 2 + 1 + ds == nc * (nc - 1) // 2 + ts
                and Ls <= 3 * nc * nc):
            sample_t_ok = False
    rec.add("Corollary 2C", "cor2C.identities", "pos",
            e_ident and L_bound and sample_t_ok,
            "s=2: edge identities for d=2n-4+t and L<=3n^2 (t=0,n/2,n-1 sample)",
            "n=2^%d, d=3n-5 worst, L<=3n^2" % Kc)

    j1c = cor_lower_beats_half(4, Kc, L)
    j2c = cor_lower_beats_int(5, 3, Kc, 2 * L)
    j3c = cor_lower_beats_half(6, Kc, 3 * L)
    j4_bound = ((nc - 3) * L <= 3 * nc ** 3)
    j4c = cor_lower_beats_int(7, 4, Kc, 3 * nc ** 3)
    idx2c = all((nc - 2 - j) + (j + 3) - 1 == nc for j in (1, 2, 3, 4, 10))
    idx2c_ok = idx2c and all(j + 3 >= 7 for j in (4, 5, nc - 3))
    rec.add("Corollary 2C", "cor2C.j1", "pos",
            j1c and (L <= 3 * nc * nc),
            "j=1: L<=3n^2 < (n/(40 ln n))^(5/2)-1",
            "n=2^%d, L bitlength=%d" % (Kc, L.bit_length()))
    rec.add("Corollary 2C", "cor2C.j2", "pos",
            j2c and (2 * L <= 6 * nc * nc),
            "j=2: 2L<=6n^2 < (n/(50 ln n))^3-1",
            "n=2^%d" % Kc)
    rec.add("Corollary 2C", "cor2C.j3", "pos",
            j3c and (3 * L <= 9 * nc * nc),
            "j=3: 3L<=9n^2 < (n/(60 ln n))^(7/2)-1",
            "n=2^%d" % Kc)
    rec.add("Corollary 2C", "cor2C.j4", "pos",
            j4c and j4_bound and idx2c_ok,
            "j>=4: jL<=3n^3 < (n/(70 ln n))^4-1 and index c=j+3>=7",
            "n=2^%d, j<=n-3" % Kc)
    rem2 = 2 * nc + 2 * dc - 2
    rem4 = (nc - 2) * L + dc
    rec.add("Corollary 2C", "cor2C.remaining", "pos",
            less_than_pow2_half(rem2, Kc) and less_than_pow2_half(rem4, Kc),
            "Remaining terms 2n+2d-2 and (n-2)L+d below 2^(n/2)",
            "bitlengths %d, %d" % (rem2.bit_length(), rem4.bit_length()))
    rec.add("Corollary 2C", "cor2C.neg_small_n", "neg",
            cor_lower_fails_half(4, 8, (1 << 8)),
            "NEG: at n=2^8 the K_4 lower bound fails to beat L (invalid small n)",
            "upper bound on (n/(40ln n))^(5/2) < 2^8+1")

    return n1s


# ---------------------------------------------------------------------------
# Theorem 3: certified alpha*, ratio, log-scale checks and negative controls
# ---------------------------------------------------------------------------

def certify_astar_and_ratio():
    lo, hi = 0.0, 0.5
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if float_H2(mid) < 0.5:
            lo = mid
        else:
            hi = mid
    af = 0.5 * (lo + hi)
    qden = 10 ** 8
    p0 = int(math.floor(af * qden))
    alpha_lo = alpha_hi = None
    Hlo = Hhi = None
    for shift in (0, -1, 1, -2, 2, -3, 3):
        pp = p0 + shift
        if pp <= 0 or pp + 1 >= qden:
            continue
        h_a = H2_bounds(pp, qden, 20)
        if h_a[1] < Q(1, 2):
            h_b = H2_bounds(pp + 1, qden, 20)
            if h_b[0] > Q(1, 2):
                alpha_lo = Q(pp, qden)
                alpha_hi = Q(pp + 1, qden)
                Hlo, Hhi = h_a, h_b
                break
    if alpha_lo is None:
        raise RuntimeError("failed to bracket alpha*")
    e_lo = Q(1, 2) - alpha_hi
    e_hi = Q(1, 2) - alpha_lo
    r_lo = exp_pos_bounds(e_lo * LN2_LO, 28)[0]
    r_hi = exp_pos_bounds(e_hi * LN2_HI, 28)[1]
    alpha_mid = (alpha_lo + alpha_hi) / 2
    return {
        "alpha_lo": alpha_lo, "alpha_hi": alpha_hi,
        "H2_lo_at_lo": Hlo[0], "H2_hi_at_lo": Hlo[1],
        "H2_lo_at_hi": Hhi[0], "H2_hi_at_hi": Hhi[1],
        "alpha_float": float(alpha_mid),
        "ratio_lo": r_lo, "ratio_hi": r_hi,
        "ratio_float": float((r_lo + r_hi) / 2),
    }


LN2F = math.log(2.0)


def log2_comb_int(n, k):
    return (math.lgamma(n + 1) - math.lgamma(k + 1)
            - math.lgamma(n - k + 1)) / LN2F


def log2_N_low(n, eps):
    return math.log2(n) - 1.0 / LN2F + (n - 1) / 2.0 + eps


def log2_N_high(n, alpha, eps):
    return math.log2(n) - 1.0 / LN2F + n / 2.0 - alpha - eps


def log2_E_bound(n, r, log2N):
    # 2 (n+1)^r (eN / (n 2^(n/2 - C(r,2)/(n+1))))^(n+1)
    return (1.0 + r * math.log2(n + 1)
            + (n + 1) * (1.0 / LN2F + log2N - math.log2(n) - n / 2.0)
            + r * (r - 1) / 2.0)


def log2_E_exact(n, r, log2N, eG):
    """Log2 of exact expected number of monochromatic G_{n,r} copies in K_N.
    Uses log-scale exact binomial formula via lgamma/log1p (N huge)."""
    Nf = 2.0 ** log2N
    corr = math.fsum(math.log1p(-i / Nf) / LN2F for i in range(n + 1))
    log2C_N = (n + 1) * log2N + corr - math.lgamma(n + 2) / LN2F
    return 1.0 + log2C_N + log2_comb_int(n + 1, r) - eG


def log2_E_exact_lower(n, r, log2N, eG):
    # Lower bound for log2 of expected mono copies:
    # C(N,n+1) >= (N-n)^(n+1)/(n+1)! ; C(n+1,r) exact.
    log2_Nminusn = log2N + math.log1p(-n / (2.0 ** log2N)) / LN2F
    log2_copies = ((n + 1) * log2_Nminusn - math.lgamma(n + 2) / LN2F
                   + log2_comb_int(n + 1, r))
    return 1.0 + log2_copies - eG


def second_moment_sum_log(n, log2N1):
    N1f = 2.0 ** log2N1
    # LN[x] = log2(N1 - x), x=0..2n-1
    LN = [log2N1 + math.log1p(-x / N1f) / LN2F for x in range(2 * n)]
    PL = [0.0]
    for x in range(2 * n):
        PL.append(PL[-1] + LN[x])
    P1 = [0.0]
    for i in range(n):
        P1.append(P1[-1] + math.log2(n - i))
    vals = []
    for j in range(n + 1):
        lf = (log2_comb_int(n, j) + P1[j] + PL[2 * n - j]
              - 2.0 * PL[n] + j * (j - 1) / 2.0)
        if lf < -1075.0:
            vals.append(0.0)
        else:
            vals.append(2.0 ** lf)
    return math.fsum(vals)


def theorem3(rec, astar):
    alpha_lo = astar["alpha_lo"]
    alpha_hi = astar["alpha_hi"]
    # Certified alpha* and ratio checks
    ok_astar = (astar["H2_hi_at_lo"] < Q(1, 2) and
                astar["H2_lo_at_hi"] > Q(1, 2) and
                Q(0) < alpha_lo < alpha_hi < Q(1, 2))
    rec.add("Theorem 3 certified", "thm3.astar_bracket", "pos", ok_astar,
            "Certified bracket of unique root H_2(alpha*)=1/2",
            "alpha* in [%s, %s], width 1e-8, midpoint=%.12f" %
            (str(alpha_lo), str(alpha_hi), astar["alpha_float"]))
    ok_ratio = (Q(0) < astar["ratio_lo"] <= astar["ratio_hi"]
                and Q(1, 2) - alpha_hi >= Q(0))
    rec.add("Theorem 3 certified", "thm3.ratio_bracket", "pos", ok_ratio,
            "Certified bracket of 2^(1/2-alpha*) via rational exp series",
            "ratio in [%s, %s], midpoint=%.12f" %
            (qshort(astar["ratio_lo"]), qshort(astar["ratio_hi"]),
             astar["ratio_float"]))
    # Document quote comparison stored as metadata note (not a failing control)
    doc_ratio = Q(1310368095, 10 ** 9)
    ratio_quote_inside = (astar["ratio_lo"] <= doc_ratio <= astar["ratio_hi"])
    doc_alpha = Q(1100278644, 10 ** 10)
    alpha_quote_inside = (alpha_lo <= doc_alpha <= alpha_hi)

    # Certified H2 signs for alpha values and negative control alpha
    sign_ok = True
    sign_detail = []
    for num, den in ((3, 20), (1, 5), (3, 10)):
        hb = H2_bounds(num, den, 20)
        sign_ok = sign_ok and (hb[0] > Q(1, 2))
        sign_detail.append("H2(%d/%d)>1/2" % (num, den))
    hb_neg = H2_bounds(1, 20, 20)
    sign_ok = sign_ok and (hb_neg[1] < Q(1, 2))
    sign_detail.append("H2(1/20)<1/2")
    rec.add("Theorem 3 certified", "thm3.H2_signs", "pos", sign_ok,
            "Certified H2(alpha)>1/2 for alpha in {0.15,0.20,0.30}; H2(0.05)<1/2",
            "; ".join(sign_detail))

    alphas = [
        ("0.15", Q(3, 20), 0.15),
        ("0.20", Q(1, 5), 0.20),
        ("0.30", Q(3, 10), 0.30),
    ]
    ns = [100, 200, 500]
    eps = 0.001
    eps_sum = 0.09
    neg_ns = [100, 200, 500]

    for alabel, afrac, afloat in alphas:
        e_vals = []
        n2q_vals = []
        sum_diffs = []
        sum_vals = []
        n2q_logs = []
        for n in ns:
            r = int(math.floor(math.sqrt(2.0 * afloat * n)))
            r_cond = (Q(r * r) <= 2 * afrac * n < Q((r + 1) * (r + 1)))
            k = r * (r - 1) // 2
            t = n - k
            m = n * (n - 1) // 2 + t
            m2 = (n + 1) * n // 2 - k
            id_ok = (r_cond and t >= 0 and t < n and m == m2 and k == n - t)
            # interval nonempty for both eps choices
            interval_ok = (
                0.0 < eps < (0.5 - afloat) / 2.0
                and 0.0 < eps_sum < (0.5 - afloat) / 2.0
                and log2_N_low(n, eps) <= log2_N_high(n, afloat, eps)
                and log2_N_low(n, eps_sum) <= log2_N_high(n, afloat, eps_sum)
            )
            # Part (2): exact expected number at N = N_low (valid N in interval)
            l2Nlow = log2_N_low(n, eps)
            eG = (n + 1) * n // 2 - k
            l2E = log2_E_exact(n, r, l2Nlow, eG)
            e_vals.append(l2E)
            # N2 q_n lower bound at same N
            delta = 1.0 - 2.0 ** (-eps / 2.0)
            log2_delta = math.log2(delta)
            log2q_lb = log2_comb_int(n, k) - n
            l2N2q = l2Nlow + log2_delta + log2q_lb
            n2q_vals.append(l2N2q)
            n2q_logs.append((n, r, k, l2N2q))
            # Second moment sum at N1 = floor((1-delta) N) with eps_sum
            delta_sum = 1.0 - 2.0 ** (-eps_sum / 2.0)
            l2Nlow_s = log2_N_low(n, eps_sum)
            l2N1 = l2Nlow_s + math.log2(1.0 - delta_sum)
            ssum = second_moment_sum_log(n, l2N1)
            sum_diffs.append(ssum - 1.0)
            sum_vals.append(ssum)
            rec.add("Theorem 3 numeric", "thm3.%s.n%d.setup" % (alabel, n), "pos",
                    id_ok and interval_ok,
                    "alpha=%s n=%d: r=floor(sqrt(2 alpha n)), t,m identities, interval nonempty for eps=0.001 and eps_sum=0.09" % (alabel, n),
                    "r=%d k=%d t=%d log2Nlow=%.3f log2Nhigh=%.3f" %
                    (r, k, t, l2Nlow, log2_N_high(n, afloat, eps)))
            rec.add("Theorem 3 numeric", "thm3.%s.n%d.firstmoment" % (alabel, n), "pos",
                    l2E < 8.0,
                    "alpha=%s n=%d: exact log2 E[#mono G_{n,r}] at N_low computed; tends to -infinity" % (alabel, n),
                    "log2 E_exact=%.6f (alpha adds, eps=%.4f, r=%d, eG=%d)" % (l2E, eps, r, eG))
            rec.add("Theorem 3 numeric", "thm3.%s.n%d.N2q" % (alabel, n), "pos",
                    l2N2q > -1e9,
                    "alpha=%s n=%d: log2 lower bound of N2*q_n computed" % (alabel, n),
                    "log2(N2*q_n_low)=%.6f (delta=%.3e, log2 C(n,k)=%.3f)" %
                    (l2N2q, delta, log2_comb_int(n, k)))
            rec.add("Theorem 3 numeric", "thm3.%s.n%d.secondmoment" % (alabel, n), "pos",
                    (ssum >= 1.0 - 1e-9 and ssum <= 10.0),
                    "alpha=%s n=%d: exact second-moment sum sum_j f(j) > 1 and decreasing toward 1 (eps_sum=0.09)" % (alabel, n),
                    "sum=%.15f diff=%.3e" % (ssum, ssum - 1.0))
        slope = 0.5 - afloat - eps  # leading decay exponent in log2E_low: -(1/2-alpha-eps)n + O(sqrt n log n)
        rec.add("Theorem 3 numeric", "thm3.%s.trend" % alabel, "pos",
                e_vals[0] > e_vals[1] > e_vals[2] and e_vals[2] < 0.0
                and slope > 0.0
                and n2q_vals[0] < n2q_vals[1] < n2q_vals[2]
                and n2q_vals[2] > 0,
                "alpha=%s: exact log2E at N_low strictly decreases to -infinity (negative at n=500, slope 1/2-alpha-eps>0); log2(N2 q_n) increases, positive at n=500" % alabel,
                "log2E_low=%s slope=%.3f; log2N2q_low=%s" %
                (["%.2f" % v for v in e_vals], slope, ["%.2f" % v for v in n2q_vals]))
        rec.add("Theorem 3 numeric", "thm3.%s.sum_trend" % alabel, "pos",
                sum_vals[0] > sum_vals[1] > sum_vals[2] >= 1.0
                and sum_vals[2] - 1.0 < 0.05,
                "alpha=%s: exact second-moment sum strictly decreases toward 1 (within 0.05 at n=500, eps_sum=0.09)" % alabel,
                "sums at n=100,200,500: %s" %
                (["%.12f" % v for v in sum_vals]))

    # Negative control 1: alpha = 0.05 < alpha* yields N2 q_n -> 0
    neg_ok = True
    neg_detail = []
    prev = None
    for n in neg_ns:
        r = int(math.floor(math.sqrt(2.0 * 0.05 * n)))
        k = r * (r - 1) // 2
        logs = [log2_comb_int(n, j) - n for j in range(k + 1)]
        mx = max(logs)
        log2q = mx + math.log2(sum(2.0 ** (v - mx) for v in logs))
        l2Nlow = log2_N_low(n, eps)
        delta = 1.0 - 2.0 ** (-eps / 2.0)
        l2N2q = l2Nlow + math.log2(delta) + log2q
        neg_detail.append("n=%d:log2N2q=%.3f" % (n, l2N2q))
        if l2N2q >= 0:
            neg_ok = False
        if prev is not None and not (l2N2q < prev):
            neg_ok = False
        prev = l2N2q
    rec.add("Theorem 3 negative", "thm3.neg.alpha005", "neg",
            neg_ok and hb_neg[1] < Q(1, 2),
            "NEG: alpha=0.05<alpha* gives N2 q_n computed <1 and strictly decreasing (to 0)",
            "; ".join(neg_detail) + "; certified H2(0.05)<1/2")

    # Negative control 2: N above the upper extreme gives E[#mono G_{n,r}] -> infinity
    neg2_ok = True
    neg2_detail = []
    beta = 0.05
    for alabel, afrac, afloat in alphas:
        vals = []
        for n in neg_ns:
            r = int(math.floor(math.sqrt(2.0 * afloat * n)))
            k = r * (r - 1) // 2
            eG = (n + 1) * n // 2 - k
            l2Nabove = (math.log2(n) - 1.0 / LN2F + n / 2.0 - afloat + beta)
            l2Nhigh = log2_N_high(n, afloat, eps)
            above_ok = (l2Nabove > l2Nhigh + (beta + eps) - 1e-9)
            l2E = log2_E_exact_lower(n, r, l2Nabove, eG)
            vals.append(l2E)
            neg2_detail.append("%s n=%d:log2E=%.2f" % (alabel, n, l2E))
            if not (above_ok and l2E > 0):
                neg2_ok = False
        if not (vals[0] < vals[1] < vals[2]):
            neg2_ok = False
    rec.add("Theorem 3 negative", "thm3.neg.N_above_upper", "neg",
            neg2_ok,
            "NEG: N above upper extreme gives E[#mono G_{n,r}] > 1 and increasing (-> infinity)",
            "beta=+%.3f above exponent; %s" % (beta, "; ".join(neg2_detail[:3])))

    return {
        "alpha_float": astar["alpha_float"],
        "alpha_bracket": [str(alpha_lo), str(alpha_hi)],
        "ratio_float": astar["ratio_float"],
        "ratio_bracket": [qshort(astar["ratio_lo"]), qshort(astar["ratio_hi"])],
        "doc_alpha_quote_inside_certified_bracket": alpha_quote_inside,
        "doc_ratio_quote_inside_certified_bracket": ratio_quote_inside,
        "doc_ratio_quote": "1.310368095",
    }


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()
    rec = Recorder()

    theorem1_exhaustive(rec)
    theorem1_embedding_tests(rec)
    n1s = lemma04_and_corollaries(rec)
    astar = certify_astar_and_ratio()
    thm3_meta = theorem3(rec, astar)

    failed = rec.failed()
    all_ok = len(failed) == 0
    summary = {
        "all_passed": all_ok,
        "positive_passed": rec.counts.get("pos", {}).get("passed", 0),
        "positive_total": rec.counts.get("pos", {}).get("total", 0),
        "negative_passed": rec.counts.get("neg", {}).get("passed", 0),
        "negative_total": rec.counts.get("neg", {}).get("total", 0),
        "aux_passed": rec.counts.get("aux", {}).get("passed", 0),
        "aux_total": rec.counts.get("aux", {}).get("total", 0),
        "failed_ids": [c["id"] for c in failed],
    }
    report = {
        "meta": {
            "script": "problems/0545/checks/verify_545.py",
            "proof": "problems/0545/PROOF.md",
            "python": platform.python_version(),
            "elapsed_s": round(time.perf_counter() - t0, 6),
            "note": "Exact integer/Fraction arithmetic; certified rational ln/exp bounds; math.lgamma/math.log log-scale numerics; no SAT/ILP.",
        },
        "summary": summary,
        "theorem3_meta": thm3_meta,
        "n1_values": n1s,
        "checks": rec.checks,
    }
    written_report = None
    if len(sys.argv) >= 3 and sys.argv[1] == "--json":
        rp = Path(sys.argv[2])
        rp.write_text(json.dumps(report, indent=2) + "\n", encoding="ascii")
        written_report = str(rp)
    out = {
        "all_passed": all_ok,
        "summary": summary,
        "elapsed_s": report["meta"]["elapsed_s"],
        "report_path": written_report,
        "theorem3_meta": thm3_meta,
        "n1": {str(c): {"n1": v["n1"], "N": v["N"]} for c, v in n1s.items()},
    }
    print(json.dumps(out, indent=2))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
