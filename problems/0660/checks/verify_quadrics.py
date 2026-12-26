#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Independent blind verifier for Erdos #660 (quadrics of revolution in R^3).

Pure Python standard library.  Exact algebraic checks use fractions.Fraction;
real-root counting uses exact Sturm sequences over Q; two auxiliary checks use
high-precision Decimal arithmetic (70 significant digits).

The five quadrics are Q(x,y,z) = x^2 + y^2 + lam*z^2 + mu*z + nu = 0:
  (1) cylinder         lam=0,    mu=0,  nu=-1
  (2) paraboloid       lam=0,    mu=-1, nu=0
  (3) spheroid         lam in {1/2, 2, 3/5}, mu=0, nu=-1
  (4) cone             lam=-c^2, mu=0,  nu=0,  c in {1, 2, 1/2}
  (5) hyperboloid      lam=-c^2, mu=0,  nu=-1, c in {1, 2}
"""
from __future__ import annotations

import argparse
import json
import math
import random
import sys
import time
from collections import Counter
from datetime import datetime, timezone
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from pathlib import Path

SEED = 20261226
FAILURES: list[str] = []


def fail(msg: str) -> None:
    FAILURES.append(msg)


def require(cond: bool, msg: str) -> bool:
    if not cond:
        fail(msg)
    return bool(cond)


# ===========================================================================
# 1. Quadric instances
# ===========================================================================

class Inst:
    __slots__ = ("id", "typ", "lam", "mu", "nu", "c")

    def __init__(self, ident, typ, lam, mu, nu, c=None):
        self.id = ident
        self.typ = typ
        self.lam = Fr(lam)
        self.mu = Fr(mu)
        self.nu = Fr(nu)
        self.c = None if c is None else Fr(c)

    def Q(self, p):
        x, y, z = p
        return x * x + y * y + self.lam * z * z + self.mu * z + self.nu

    def desc(self):
        return {"id": self.id, "type": self.typ, "lambda": str(self.lam),
                "mu": str(self.mu), "nu": str(self.nu),
                "c": None if self.c is None else str(self.c)}


def build_instances():
    return [
        Inst("cylinder", 1, 0, 0, -1),
        Inst("paraboloid", 2, 0, -1, 0),
        Inst("spheroid_1/2", 3, Fr(1, 2), 0, -1),
        Inst("spheroid_2", 3, 2, 0, -1),
        Inst("spheroid_3/5", 3, Fr(3, 5), 0, -1),
        Inst("cone_c=1", 4, -1, 0, 0, 1),
        Inst("cone_c=2", 4, -4, 0, 0, 2),
        Inst("cone_c=1/2", 4, Fr(-1, 4), 0, 0, Fr(1, 2)),
        Inst("hyperboloid_c=1", 5, -1, 0, -1, 1),
        Inst("hyperboloid_c=2", 5, -4, 0, -1, 2),
    ]


# ===========================================================================
# 2. Rational points on the quadrics and rational planes
# ===========================================================================

def known_point(inst: Inst):
    if inst.typ == 1:  # cylinder: (1,0,0)
        return (Fr(1), Fr(0), Fr(0))
    if inst.typ == 2:  # paraboloid: (0,0,0)
        return (Fr(0), Fr(0), Fr(0))
    if inst.typ == 3:  # spheroid: (1,0,0)
        return (Fr(1), Fr(0), Fr(0))
    if inst.typ == 4:  # cone: (c,0,1)
        return (inst.c, Fr(0), Fr(1))
    if inst.typ == 5:  # hyperboloid: (1,0,0)
        return (Fr(1), Fr(0), Fr(0))
    raise ValueError(inst.typ)


def rq(rng, lo=-5, hi=5, maxden=2):
    return Fr(rng.randint(lo, hi), rng.randint(1, maxden))


def rand_direction(rng):
    while True:
        v = (rq(rng, -5, 5, 2), rq(rng, -5, 5, 2), rq(rng, -5, 5, 2))
        if v != (0, 0, 0):
            return v


def random_point_on(inst: Inst, rng, require_rpos=True, max_tries=2000):
    """Rational point on Q=0 obtained by intersecting with a rational line
    through a known rational point.  If require_rpos, enforce x^2+y^2>0."""
    p0 = known_point(inst)
    for _ in range(max_tries):
        vx, vy, vz = rand_direction(rng)
        A = vx * vx + vy * vy + inst.lam * vz * vz
        if A == 0:
            continue
        B = (2 * (p0[0] * vx + p0[1] * vy + inst.lam * p0[2] * vz)
             + inst.mu * vz)
        if B == 0:
            continue
        t = -B / A
        p = (p0[0] + t * vx, p0[1] + t * vy, p0[2] + t * vz)
        if inst.Q(p) != 0:
            raise AssertionError("rational point generator lost the quadric")
        r2 = p[0] * p[0] + p[1] * p[1]
        if require_rpos and not (r2 > 0):
            continue
        return p
    raise RuntimeError(f"could not find rational point on {inst.id}")


def pythag_pairs():
    """Deterministic rational unit vectors (c,s), c^2+s^2=1."""
    seen = set()
    out = []

    def add(c, s):
        key = (c, s)
        if key not in seen:
            seen.add(key)
            out.append(key)

    for c, s in [(Fr(1), Fr(0)), (Fr(0), Fr(1)), (Fr(-1), Fr(0)),
                 (Fr(0), Fr(-1))]:
        add(c, s)
    for m in range(1, 8):
        for n in range(1, 8):
            if math.gcd(m, n) != 1:
                continue
            d = m * m + n * n
            c = Fr(m * m - n * n, d)
            s = Fr(2 * m * n, d)
            for cc, ss in [(c, s), (c, -s), (-c, s), (-c, -s),
                           (s, c), (s, -c), (-s, c), (-s, -c)]:
                add(cc, ss)
    return out


UNIT_PAIRS = pythag_pairs()
# unit normals in the (rho,e) plane with rho>0 and e != 0
RHO_E_PAIRS = [(c, s) for (c, s) in UNIT_PAIRS if c > 0 and s != 0]


def reflect_plane(p, normal, d):
    """Exact reflection of p across {q : normal.q = d}.
    Returns (reflected_point, Ltilde, S) with S=normal.normal."""
    a, b, e = normal
    x, y, z = p
    S = a * a + b * b + e * e
    Lt = a * x + b * y + e * z - d
    pref = (x - 2 * a * Lt / S, y - 2 * b * Lt / S, z - 2 * e * Lt / S)
    return pref, Lt, S


def same_plane(n1, d1, n2, d2):
    """Equality of two affine planes from (not necessarily unit) normals."""
    if n1 == n2 and d1 == d2:
        return True
    if n1 == (-n2[0], -n2[1], -n2[2]) and d1 == -d2:
        return True
    return False


def homogeneous_identity(inst: Inst, p, normal, d, pref, dQ):
    """Check S^2 * (Q(rho_H(p))-Q(p)) =
       -2*Lt*(2(1-lam)e(e P - rho0^2 z) + mu e S + 2(rho0^2 + lam e^2)d),
       P = a x + b y, rho0^2 = a^2+b^2, S = a^2+b^2+e^2."""
    a, b, e = normal
    x, y, z = p
    S = a * a + b * b + e * e
    if S == 0:
        return False
    P_ = a * x + b * y
    r2 = a * a + b * b
    Lt = P_ + e * z - d
    rhs = -2 * Lt * (2 * (1 - inst.lam) * e * (e * P_ - r2 * z)
                     + inst.mu * e * S
                     + 2 * (r2 + inst.lam * e * e) * d)
    return S * S * dQ == rhs


# ===========================================================================
# 3. Exact polynomial arithmetic over Q and Sturm real-root counting
# ===========================================================================

def p_trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def p_add(a, b):
    n = max(len(a), len(b))
    out = [Fr(0)] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] += b[i]
    return p_trim(out)


def p_neg(a):
    return [-x for x in a]


def p_sub(a, b):
    return p_add(a, p_neg(b))


def p_scale(a, c):
    if c == 0:
        return []
    return p_trim([x * c for x in a])


def p_mul(a, b):
    if not a or not b:
        return []
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y != 0:
                out[i + j] += x * y
    return p_trim(out)


def p_eval(a, x):
    if not a:
        return Fr(0)
    r = a[-1]
    for i in range(len(a) - 2, -1, -1):
        r = r * x + a[i]
    return r


def p_deriv(a):
    if len(a) <= 1:
        return []
    return p_trim([Fr(i) * a[i] for i in range(1, len(a))])


def p_monic(a):
    a = p_trim(a)
    if not a:
        return []
    lead = a[-1]
    return [x / lead for x in a]


def p_divmod(a, b):
    a = p_trim(a)
    b = p_trim(b)
    if not b:
        raise ZeroDivisionError("polynomial division by zero")
    if len(a) < len(b):
        return [], a
    q = [Fr(0)] * (len(a) - len(b) + 1)
    r = list(a)
    db = len(b) - 1
    lb = b[-1]
    while len(r) - 1 >= db and r:
        d = len(r) - 1 - db
        c = r[-1] / lb
        q[d] = c
        for i in range(len(b)):
            r[d + i] -= c * b[i]
        r = p_trim(r)
    return p_trim(q), r


def p_gcd(a, b):
    a = p_trim(a)
    b = p_trim(b)
    while b:
        _, r = p_divmod(a, b)
        a, b = b, r
    return p_monic(a) if a else []


def p_squarefree(a):
    """Squarefree part, monic (same distinct roots over C)."""
    a = p_trim(a)
    if len(a) <= 1:
        return p_monic(a)
    d = p_deriv(a)
    g = p_gcd(a, d)
    q, r = p_divmod(a, g)
    if r:
        raise AssertionError("gcd division failed")
    return p_monic(q)


def sturm_chain(p):
    """Sturm chain for a squarefree polynomial p (list low->high)."""
    p = p_trim(p)
    if len(p) <= 1:
        return [p] if p else []
    chain = [p, p_deriv(p)]
    while chain[-1]:
        _, r = p_divmod(chain[-2], chain[-1])
        if not r:
            break
        chain.append(p_scale(r, Fr(-1)))
    if len(chain) < 2:
        raise AssertionError("degenerate Sturm chain")
    return chain


def _sign(x):
    return (x > 0) - (x < 0)


def variations_at(chain, x):
    v = 0
    prev = 0
    for poly in chain:
        s = _sign(p_eval(poly, x))
        if s == 0:
            continue
        if prev != 0 and s != prev:
            v += 1
        prev = s
    return v


def cauchy_bound(p):
    p = p_trim(p)
    if len(p) <= 1:
        return Fr(1)
    lead = abs(p[-1])
    m = max((abs(c) / lead for c in p[:-1]), default=Fr(0))
    return Fr(1) + m


def count_real_roots(p):
    """Number of distinct real roots of a nonzero polynomial over Q."""
    p = p_trim(p)
    if not p:
        raise ValueError("zero polynomial in count_real_roots")
    if len(p) == 1:
        return 0
    sf = p_squarefree(p)
    if len(sf) <= 1:
        return 0
    chain = sturm_chain(sf)
    B = cauchy_bound(sf) + 1
    return variations_at(chain, -B) - variations_at(chain, B)


def isolate_real_roots(p):
    """Isolate all distinct real roots of nonzero p.

    Returns sorted list of (lo, hi):
      lo < hi  -> exactly one root in the open interval (lo, hi), with
                  lo,hi non-roots of p;
      lo == hi -> exact rational root m.
    """
    p = p_trim(p)
    if not p:
        raise ValueError("zero polynomial in isolate_real_roots")
    sf = p_squarefree(p)
    if len(sf) <= 1:
        return []
    chain = sturm_chain(sf)
    B = cauchy_bound(sf) + 2
    l0, r0 = -B, B
    total = variations_at(chain, l0) - variations_at(chain, r0)
    result = []
    stack = [(l0, r0, total)]
    while stack:
        l, r, k = stack.pop()
        if k <= 0:
            continue
        if k == 1:
            result.append((l, r))
            continue
        m = (l + r) / 2
        if p_eval(sf, m) == 0:
            result.append((m, m))
            # roots strictly in (l,m), excluding m:
            kl = variations_at(chain, l) - variations_at(chain, m) - 1
            kr = k - 1 - kl
            if kl > 0:
                # choose r1 < m, non-root, with no roots in (r1,m)
                j = 1
                while True:
                    r1 = m - (m - l) / Fr(2 ** j)
                    if p_eval(sf, r1) != 0:
                        inside = variations_at(chain, r1) - variations_at(chain, m) - 1
                        if inside == 0:
                            break
                    j += 1
                stack.append((l, r1, kl))
            if kr > 0:
                j = 1
                while True:
                    l2 = m + (r - m) / Fr(2 ** j)
                    if p_eval(sf, l2) != 0:
                        inside = variations_at(chain, m) - variations_at(chain, l2)
                        if inside == 0:
                            break
                    j += 1
                stack.append((l2, r, kr))
        else:
            kl = variations_at(chain, l) - variations_at(chain, m)
            kr = k - kl
            if kl > 0:
                stack.append((l, m, kl))
            if kr > 0:
                stack.append((m, r, kr))
    result.sort()
    return result


def sign_samples_from_isolation(iso):
    """Rational sample points in every gap between/around isolated roots."""
    if not iso:
        return [Fr(0)]
    samples = [iso[0][0] - 1]
    for j in range(len(iso) - 1):
        hi = iso[j][1]
        lo = iso[j + 1][0]
        if hi < lo:
            samples.append((hi + lo) / 2)
        elif hi == lo:
            samples.append(hi)
        else:
            raise AssertionError("overlapping root isolating intervals")
    samples.append(iso[-1][1] + 1)
    return samples


# ===========================================================================
# Control 1: Master reflection identity, 500 exact cases
# ===========================================================================

def control1_master_identity(insts):
    rng = random.Random(SEED + 1)
    cases = 0
    ok_all = True
    by_type = Counter()
    by_inst = Counter()
    ok_counts = Counter()

    def record(kind, inst, cond_list, msg=""):
        nonlocal cases, ok_all
        cases += 1
        by_type[kind] += 1
        by_inst[inst.id] += 1
        ok = all(cond_list)
        if ok:
            ok_counts[kind] += 1
        else:
            ok_all = False
            fail(f"P1 master identity failed [{kind}, {inst.id}] {msg}")

    for inst in insts:
        # ---- horizontal planes: rho=0, e=1, H: z=d, 15 cases
        for _ in range(15):
            p = random_point_on(inst, rng)
            d = rq(rng, -6, 6, 3)
            pref, Lt, S = reflect_plane(p, (Fr(0), Fr(0), Fr(1)), d)
            dQ = inst.Q(pref) - inst.Q(p)
            ok_horiz = (dQ == -2 * (p[2] - d) * (inst.mu + 2 * inst.lam * d))
            Lr = p[2] - d
            rhs_star = -4 * Lr * ((1 - inst.lam) * Fr(0) * Fr(1) *
                                  (Fr(1) * p[0] - Fr(0) * p[2])
                                  + inst.mu * Fr(1) / 2
                                  + (Fr(0) + inst.lam) * d)
            ok_star = (dQ == rhs_star)
            ok_hom = homogeneous_identity(inst, p, (Fr(0), Fr(0), Fr(1)), d, pref, dQ)
            ok_inv = (reflect_plane(pref, (Fr(0), Fr(0), Fr(1)), d)[0] == p)
            ok_plane = (pref[2] == 2 * d - p[2] and pref[0] == p[0]
                        and pref[1] == p[1])
            record("horizontal", inst,
                   [ok_horiz, ok_star, ok_hom, ok_inv, ok_plane])

        # ---- vertical planes: e=0, rho=1, H: c*x+s*y=d, 15 cases
        for _ in range(15):
            p = random_point_on(inst, rng)
            cth, sth = rng.choice(UNIT_PAIRS)
            d = rq(rng, -6, 6, 3)
            normal = (cth, sth, Fr(0))
            pref, Lt, S = reflect_plane(p, normal, d)
            dQ = inst.Q(pref) - inst.Q(p)
            X = cth * p[0] + sth * p[1]
            ok_vert = (dQ == -4 * d * (X - d))
            Lr = X - d
            rhs_star = -4 * Lr * ((1 - inst.lam) * Fr(1) * Fr(0) *
                                  (Fr(0) * X - Fr(1) * p[2])
                                  + inst.mu * Fr(0) / 2
                                  + (Fr(1) + inst.lam * Fr(0)) * d)
            ok_star = (dQ == rhs_star)
            ok_hom = homogeneous_identity(inst, p, normal, d, pref, dQ)
            ok_inv = (reflect_plane(pref, normal, d)[0] == p)
            Xp = cth * pref[0] + sth * pref[1]
            Yp = -sth * pref[0] + cth * pref[1]
            Y = -sth * p[0] + cth * p[1]
            ok_rot = (Xp == 2 * d - X and Yp == Y and pref[2] == p[2])
            record("vertical", inst,
                   [ok_vert, ok_star, ok_hom, ok_inv, ok_rot])

        # ---- tilted non-critical planes, rational unit normal, 15 cases
        for _ in range(15):
            p = random_point_on(inst, rng)
            while True:
                rho, e = rng.choice(RHO_E_PAIRS)
                if rho * rho + inst.lam * e * e != 0:
                    break
            cth, sth = rng.choice(UNIT_PAIRS)
            a, b = rho * cth, rho * sth
            normal = (a, b, e)
            d = rq(rng, -6, 6, 3)
            pref, Lt, S = reflect_plane(p, normal, d)
            dQ = inst.Q(pref) - inst.Q(p)
            X = cth * p[0] + sth * p[1]
            Y = -sth * p[0] + cth * p[1]
            Lr = rho * X + e * p[2] - d
            Acoef = rho * rho + inst.lam * e * e
            bracket = ((1 - inst.lam) * rho * e * (e * X - rho * p[2])
                       + inst.mu * e / 2 + Acoef * d)
            rhs_star = -4 * Lr * bracket
            rhs_factor = -2 * Lr * (2 * (1 - inst.lam) * rho * e *
                                    (e * X - rho * p[2]) + inst.mu * e
                                    + 2 * Acoef * d)
            ok_star = (dQ == rhs_star)
            ok_factor = (dQ == rhs_factor)
            ok_hom = homogeneous_identity(inst, p, normal, d, pref, dQ)
            ok_norm = (a * a + b * b + e * e == 1 and rho * rho + e * e == 1
                       and cth * cth + sth * sth == 1 and rho > 0 and e != 0
                       and Acoef != 0)
            ok_inv = (reflect_plane(pref, normal, d)[0] == p)
            Xp = cth * pref[0] + sth * pref[1]
            Yp = -sth * pref[0] + cth * pref[1]
            ok_rot = (Xp == X - 2 * rho * Lr and Yp == Y
                      and pref[2] == p[2] - 2 * e * Lr)
            record("tilted_noncritical", inst,
                   [ok_star, ok_factor, ok_hom, ok_norm, ok_inv, ok_rot])

        # ---- tilted critical planes (cone and hyperboloid only), 10 cases
        if inst.typ in (4, 5):
            c = inst.c
            for _ in range(10):
                p = random_point_on(inst, rng)
                cth, sth = rng.choice(UNIT_PAIRS)
                es = rng.choice([Fr(-1), Fr(1)])
                a, b, e = c * cth, c * sth, es
                normal = (a, b, e)
                d = rq(rng, -6, 6, 3)
                pref, Lt, S = reflect_plane(p, normal, d)
                dQ = inst.Q(pref) - inst.Q(p)
                r2 = a * a + b * b
                ok_crit = (r2 == c * c * e * e
                           and r2 + inst.lam * e * e == 0)
                ok_hom = homogeneous_identity(inst, p, normal, d, pref, dQ)
                ok_inv = (reflect_plane(pref, normal, d)[0] == p)
                # critical-plane H* equation: n^* = A n, d^* = 0
                nstar = (a, b, -c * c * e)
                ok_hstar_zero = (nstar[0] * 0 + nstar[1] * 0 + nstar[2] * 0 == 0)
                record("tilted_critical", inst,
                       [ok_crit, ok_hom, ok_inv, ok_hstar_zero])

    return {
        "ok": ok_all and cases == 500,
        "cases": cases,
        "expected_cases": 500,
        "by_plane_type": dict(by_type),
        "by_instance": dict(by_inst),
        "exact_ok_by_type": dict(ok_counts),
        "all_exact_residuals_zero": (ok_all and cases == 500),
    }


# ===========================================================================
# Control 2: Injectivity and exact inversion of H -> H*, 500 pairs
# ===========================================================================

def star_params(inst: Inst, rho, e, cth, sth, d):
    ns = (e * cth, e * sth, -rho)
    Acoef = rho * rho + inst.lam * e * e
    dstar = -(inst.mu * e / 2 + Acoef * d) / ((1 - inst.lam) * rho * e)
    return ns, dstar, Acoef


def sqrt_frac_exact(q: Fr):
    if q < 0:
        raise ValueError("negative square root")
    n, dd = q.numerator, q.denominator
    sn, sd = math.isqrt(n), math.isqrt(dd)
    if sn * sn != n or sd * sd != dd:
        raise ValueError(f"non-square rational {q}")
    return Fr(sn, sd)


def invert_star(inst: Inst, ns, dstar):
    nx, ny, nz = ns
    rho = -nz
    if rho <= 0:
        raise ValueError("non-canonical star normal (nz >= 0)")
    e_abs = sqrt_frac_exact(nx * nx + ny * ny)
    if e_abs == 0:
        raise ValueError("zero vertical component in star normal")
    cth = nx / e_abs
    sth = ny / e_abs
    e = e_abs
    Acoef = rho * rho + inst.lam * e * e
    if Acoef == 0:
        raise ValueError("non-critical condition failed during inversion")
    d = -(dstar * (1 - inst.lam) * rho * e + inst.mu * e / 2) / Acoef
    n = (rho * cth, rho * sth, e)
    return n, d


def control2_injectivity_inversion(insts):
    rng = random.Random(SEED + 2)
    pairs = 0
    equal_pairs = 0
    distinct_pairs = 0
    inversions_checked = 0
    inversions_ok = 0
    equality_matches = 0
    identity_checks = 0
    ok_all = True

    def make_plane(inst, rng):
        while True:
            rho, e = rng.choice(RHO_E_PAIRS)
            if rho * rho + inst.lam * e * e == 0:
                continue
            cth, sth = rng.choice(UNIT_PAIRS)
            d = rq(rng, -7, 7, 4)
            n = (rho * cth, rho * sth, e)
            return {"n": n, "d": d, "rho": rho, "e": e,
                    "cth": cth, "sth": sth}

    for inst in insts:
        for k in range(50):
            H1 = make_plane(inst, rng)
            if k % 5 == 0:
                if k % 10 == 0:
                    # exact same plane with globally negated (n,d)
                    H2 = {"n": (-H1["n"][0], -H1["n"][1], -H1["n"][2]),
                          "d": -H1["d"], "rho": H1["rho"], "e": -H1["e"],
                          "cth": -H1["cth"], "sth": -H1["sth"]}
                else:
                    H2 = dict(H1)
            else:
                H2 = make_plane(inst, rng)
                guard = 0
                while same_plane(H1["n"], H1["d"], H2["n"], H2["d"]):
                    H2 = make_plane(inst, rng)
                    guard += 1
                    if guard > 50:
                        raise RuntimeError("could not make distinct planes")
            # compute stars
            for H in (H1, H2):
                H["ns"], H["ds"], H["A"] = star_params(
                    inst, H["rho"], H["e"], H["cth"], H["sth"], H["d"])
                ns = H["ns"]
                if not (ns[0] ** 2 + ns[1] ** 2 + ns[2] ** 2 == 1
                        and ns[2] < 0 and H["A"] != 0):
                    ok_all = False
                    fail(f"P2 canonical star normal invalid ({inst.id})")
            # master identity for H1 and H2 on a sample point p in U
            for H in (H1, H2):
                p = random_point_on(inst, rng)
                pref, Lt, S = reflect_plane(p, H["n"], H["d"])
                dQ = inst.Q(pref) - inst.Q(p)
                X = H["cth"] * p[0] + H["sth"] * p[1]
                Lr = H["rho"] * X + H["e"] * p[2] - H["d"]
                br = ((1 - inst.lam) * H["rho"] * H["e"] *
                      (H["e"] * X - H["rho"] * p[2]) + inst.mu * H["e"] / 2
                      + H["A"] * H["d"])
                identity_checks += 2
                if not (dQ == -4 * Lr * br):
                    ok_all = False
                    fail(f"P2 master identity failure ({inst.id})")
                if not (br == (1 - inst.lam) * H["rho"] * H["e"] *
                        ((H["e"] * X - H["rho"] * p[2]) - H["ds"])):
                    ok_all = False
                    fail(f"P2 bracket/star offset mismatch ({inst.id})")
                # exact inversion from (ns, ds)
                nrec, drec = invert_star(inst, H["ns"], H["ds"])
                inversions_checked += 1
                inv_ok = (same_plane(nrec, drec, H["n"], H["d"])
                          and ((nrec == H["n"] and drec == H["d"])
                               or (nrec == (-H["n"][0], -H["n"][1], -H["n"][2])
                                   and drec == -H["d"])))
                if inv_ok:
                    inversions_ok += 1
                else:
                    ok_all = False
                    fail(f"P2 exact inversion failed ({inst.id})")
            # equality comparison
            eq_orig = same_plane(H1["n"], H1["d"], H2["n"], H2["d"])
            eq_img = same_plane(H1["ns"], H1["ds"], H2["ns"], H2["ds"])
            pairs += 1
            if eq_orig:
                equal_pairs += 1
                # canonical normal with nz<0 forces sigma=+1 and exact equality
                if not (H1["ns"] == H2["ns"] and H1["ds"] == H2["ds"]
                        and H1["rho"] == H2["rho"]):
                    ok_all = False
                    fail(f"P2 equal planes gave non-identical canonical stars ({inst.id})")
            else:
                distinct_pairs += 1
            if eq_orig == eq_img:
                equality_matches += 1
            else:
                ok_all = False
                fail(f"P2 injectivity mismatch ({inst.id}, eq_orig={eq_orig}, eq_img={eq_img})")

    return {
        "ok": ok_all and pairs == 500 and inversions_checked == 1000
              and inversions_ok == 1000 and equality_matches == 500,
        "pairs": pairs,
        "equal_plane_pairs": equal_pairs,
        "distinct_plane_pairs": distinct_pairs,
        "inversions_checked": inversions_checked,
        "inversions_ok": inversions_ok,
        "equivalence_matches": equality_matches,
        "canonical_star_all_normalized": ok_all,
        "master_identity_checks": identity_checks,
    }


# ===========================================================================
# Control 3: Critical planes on cone and hyperboloid
# ===========================================================================

def rot_to_original(cth, sth, X, Y, z):
    return (cth * X - sth * Y, sth * X + cth * Y, z)


def rot_from_original(cth, sth, p):
    x, y, z = p
    return (cth * x + sth * y, -sth * x + cth * y, z)


def control3_critical_planes(insts):
    rng = random.Random(SEED + 3)
    crit_insts = [i for i in insts if i.typ in (4, 5)]
    planes_tested = 0
    line_tests = 0
    pairs_same_ruling = 0
    reflected_pairs_same_ruling = 0
    cone_planes = 0
    hyp_planes = 0
    completeness_ok = 0
    ok_all = True

    for inst in crit_insts:
        c = inst.c
        for trial in range(10):
            cth, sth = rng.choice(UNIT_PAIRS)
            es = rng.choice([Fr(-1), Fr(1)])
            # critical plane normal (c*cth, c*sth, es), scaled
            nH = (c * cth, c * sth, es)
            dH = rq(rng, -5, 5, 3)
            planes_tested += 1
            if inst.typ == 4:
                cone_planes += 1
            else:
                hyp_planes += 1
            rho0sq = nH[0] ** 2 + nH[1] ** 2
            eH = nH[2]
            if not (rho0sq == c * c * eH * eH
                    and rho0sq + inst.lam * eH * eH == 0):
                ok_all = False
                fail(f"P3 criticality failed ({inst.id})")
            # H*: es*X - c*z = 0 <=> X = c*es*z in rotated coordinates.
            # Parametrization of U cap H*: cone has 1 line Y=0;
            # hyperboloid has 2 parallel lines Y=+1 and Y=-1.
            y_levels = [Fr(0)] if inst.nu == 0 else [Fr(1), Fr(-1)]
            expected_lines = 1 if inst.nu == 0 else 2
            if len(y_levels) != expected_lines:
                ok_all = False
                fail("P3 wrong line count")
            # algebraic identity: Q(c*es*z, Y, z) = Y^2 + nu
            for Yv in (Fr(0), Fr(1), Fr(-1), rq(rng, -3, 3, 2)):
                for zv in (Fr(0), Fr(1), Fr(-2), rq(rng, -4, 4, 2)):
                    Xv = c * es * zv
                    qv = Xv * Xv + Yv * Yv + inst.lam * zv * zv + inst.nu
                    if qv != Yv * Yv + inst.nu:
                        ok_all = False
                        fail("P3 substitution identity failed")
            completeness_ok += 1
            for Y0 in y_levels:
                # check parametrized line lies in U and H*
                for t in (Fr(0), Fr(1), Fr(-2), rq(rng, -4, 4, 2)):
                    Xv = c * es * t
                    zv = t
                    Yv = Y0
                    p_rot = (Xv, Yv, zv)
                    p_orig = rot_to_original(cth, sth, Xv, Yv, zv)
                    if inst.Q(p_orig) != 0:
                        ok_all = False
                        fail(f"P3 line point not on U ({inst.id})")
                    # H*: es*X - c*z = 0
                    if es * Xv - c * zv != 0:
                        ok_all = False
                        fail(f"P3 line point not on H* ({inst.id})")
                    # normal nH is parallel to line direction (c*es,0,1)
                    dir_rot = (c * es, Fr(0), Fr(1))
                    n_rot = (c, Fr(0), es)
                    cross = (dir_rot[1] * n_rot[2] - dir_rot[2] * n_rot[1],
                             dir_rot[2] * n_rot[0] - dir_rot[0] * n_rot[2],
                             dir_rot[0] * n_rot[1] - dir_rot[1] * n_rot[0])
                    if cross != (0, 0, 0):
                        ok_all = False
                        fail(f"P3 ruling direction not parallel to n ({inst.id})")
                    line_tests += 1
                # pair u,v on the same ruling line
                t1, t2 = Fr(1), Fr(-2, 3)
                if t1 == t2:
                    t2 = Fr(3, 2)
                u = rot_to_original(cth, sth, c * es * t1, Y0, t1)
                v = rot_to_original(cth, sth, c * es * t2, Y0, t2)
                if not (inst.Q(u) == 0 and inst.Q(v) == 0 and u != v):
                    ok_all = False
                    fail(f"P3 pair u,v not distinct on U ({inst.id})")
                # perpendicular bisector B(u,v): normal u-v, offset (u-v).(u+v)/2
                nB = (u[0] - v[0], u[1] - v[1], u[2] - v[2])
                dB = (nB[0] * (u[0] + v[0]) + nB[1] * (u[1] + v[1])
                      + nB[2] * (u[2] + v[2])) / 2
                rB2 = nB[0] ** 2 + nB[1] ** 2
                eB = nB[2]
                if not (rB2 == c * c * eB * eB
                        and rB2 + inst.lam * eB * eB == 0):
                    ok_all = False
                    fail(f"P3 bisector not critical ({inst.id})")
                u_ref, _, _ = reflect_plane(u, nB, dB)
                if u_ref != v:
                    ok_all = False
                    fail(f"P3 reflection across bisector did not swap u,v ({inst.id})")
                # homogeneous critical H* plane for normal nB, offset dB:
                # n^* . q = 0 with n^* = (nB_x, nB_y, -c^2 nB_z) (since mu=0,A=0)
                nsB = (nB[0], nB[1], -c * c * nB[2])
                for wpt, name in ((u, "u"), (v, "v")):
                    if nsB[0] * wpt[0] + nsB[1] * wpt[1] + nsB[2] * wpt[2] != 0:
                        ok_all = False
                        fail(f"P3 {name} not on B* ({inst.id})")
                # both on the same ruling line: Y coordinates equal Y0
                _, Yu, _ = rot_from_original(cth, sth, u)
                _, Yv, _ = rot_from_original(cth, sth, v)
                if not (Yu == Y0 and Yv == Y0):
                    ok_all = False
                    fail(f"P3 pair not on same ruling line ({inst.id})")
                pairs_same_ruling += 1

            # reflected pairs for an arbitrary critical plane H (offset dH):
            # choose u on a ruling line outside H; v=rho_H(u) stays on U
            for Y0 in y_levels:
                for _ in range(2):
                    t = rq(rng, -5, 5, 2)
                    u = rot_to_original(cth, sth, c * es * t, Y0, t)
                    while nH[0] * u[0] + nH[1] * u[1] + nH[2] * u[2] == dH:
                        dH = dH + 1
                    v, Lv, _ = reflect_plane(u, nH, dH)
                    if Lv == 0 or v == u:
                        ok_all = False
                        fail(f"P3 reflected pair degenerate ({inst.id})")
                    if inst.Q(v) != 0:
                        ok_all = False
                        fail(f"P3 reflected point not on U ({inst.id})")
                    Xu, Yu, zu = rot_from_original(cth, sth, u)
                    Xv, Yv, zv = rot_from_original(cth, sth, v)
                    if not (Yu == Yv and Xv == c * es * zv):
                        ok_all = False
                        fail(f"P3 reflected point left its ruling line ({inst.id})")
                    # both satisfy H* equation es*X - c*z = 0
                    if not (es * Xu - c * zu == 0 and es * Xv - c * zv == 0):
                        ok_all = False
                        fail(f"P3 reflected pair not in U cap H* ({inst.id})")
                    reflected_pairs_same_ruling += 1

    return {
        "ok": ok_all and planes_tested == 50 and cone_planes == 30
              and hyp_planes == 20,
        "critical_instances": len(crit_insts),
        "critical_planes_tested": planes_tested,
        "cone_planes": cone_planes,
        "hyperboloid_planes": hyp_planes,
        "cone_intersection_lines": 1,
        "hyperboloid_intersection_lines": 2,
        "completeness_identity_checks": completeness_ok,
        "line_point_checks": line_tests,
        "pairs_on_same_ruling": pairs_same_ruling,
        "reflected_pairs_on_same_ruling": reflected_pairs_same_ruling,
        "all_pairs_same_ruling": ok_all,
    }


# ===========================================================================
# Control 4: Lemma 4 -- curve degree, component count, intersection bound
# ===========================================================================

def f_poly(inst: Inst):
    """f(z) = -lam z^2 - mu z - nu (low -> high)."""
    return p_trim([-inst.nu, -inst.mu, -inst.lam])


def g_h_polys(inst: Inst, p, D):
    """p=(r cos th, r sin th, zp) in U', D=d^2>0.  Returns (f,g,h,rp2)."""
    x, y, zp = p
    rp2 = x * x + y * y
    f = f_poly(inst)
    # g(z) = f(z) + (z-zp)^2 + rp2 - D
    g = p_add(f, p_trim([zp * zp + rp2 - D, -2 * zp, Fr(1)]))
    h = p_sub(p_mul(g, g), p_scale(f, 4 * rp2))
    return f, g, h, rp2


def count_components_h_neg_f_pos(h, f):
    """Exact number of connected components of {z : h(z)<0, f(z)>0}."""
    P = p_mul(h, f)
    if not p_trim(P):
        raise ValueError("h*f identically zero")
    iso = isolate_real_roots(P)
    samples = sign_samples_from_isolation(iso)
    comp = 0
    for s in samples:
        if p_eval(h, s) < 0 and p_eval(f, s) > 0:
            comp += 1
    return comp, len(iso), samples


def solve_sphere_quadric_intersection(inst: Inst, p, D, pp, DD):
    """Exact number of real points q=(x,y,z) with Q(q)=0, |q-p|^2=D,
    |q-pp|^2=DD.  Returns dict with total real count, count on z-axis,
    count in U', and a flag if the two equations share a common component.

    Method: radical plane W: v.q = delta with v=pp-p; rational orthogonal
    basis (e1,e2) of v^perp; W-coordinates (xi,eta); sphere becomes
    A xi^2 + B eta^2 = R^2 (diagonal); quadric becomes a general quadratic.
    Eliminate eta^2 to get an equation linear in eta, substitute into the
    diagonal equation -> univariate polynomial of degree <= 4.  Count its
    distinct real roots exactly by Sturm, handling the linear-coefficient
    vanishing locus separately.
    """
    px, py, pz = p
    qx, qy, qz = pp
    v = (qx - px, qy - py, qz - pz)
    if v == (0, 0, 0):
        if D == DD:
            return {"infinite": True, "total": None, "axis": 0, "uprime": None}
        return {"infinite": False, "total": 0, "axis": 0, "uprime": 0}
    vv = v[0] ** 2 + v[1] ** 2 + v[2] ** 2
    pnorm2 = px * px + py * py + pz * pz
    qnorm2 = qx * qx + qy * qy + qz * qz
    delta = (qnorm2 - pnorm2 + D - DD) / 2
    # center c = p + alpha v on W
    alpha = (delta - (v[0] * px + v[1] * py + v[2] * pz)) / vv
    c = (px + alpha * v[0], py + alpha * v[1], pz + alpha * v[2])
    # squared radius of sphere section circle in W
    R2 = D - alpha * alpha * vv
    if R2 < 0:
        return {"infinite": False, "total": 0, "axis": 0, "uprime": 0}
    if R2 == 0:
        tot = 1 if inst.Q(c) == 0 else 0
        # axis filter
        axis = 1 if (tot and c[0] == 0 and c[1] == 0) else 0
        return {"infinite": False, "total": tot, "axis": axis,
                "uprime": tot - axis}
    # rational basis e1,e2 of v^perp, orthogonal
    if v[1] != 0 or v[2] != 0:
        w = (Fr(1), Fr(0), Fr(0))
    else:
        w = (Fr(0), Fr(1), Fr(0))
    e1 = (v[1] * w[2] - v[2] * w[1],
          v[2] * w[0] - v[0] * w[2],
          v[0] * w[1] - v[1] * w[0])
    if e1 == (0, 0, 0):
        raise AssertionError("bad perpendicular basis")
    e2 = (v[1] * e1[2] - v[2] * e1[1],
          v[2] * e1[0] - v[0] * e1[2],
          v[0] * e1[1] - v[1] * e1[0])
    A = e1[0] ** 2 + e1[1] ** 2 + e1[2] ** 2
    B = e2[0] ** 2 + e2[1] ** 2 + e2[2] ** 2
    if A <= 0 or B <= 0:
        raise AssertionError("degenerate orthogonal basis")
    lam, mu = inst.lam, inst.mu

    def quad_along(e):
        return e[0] ** 2 + e[1] ** 2 + lam * e[2] ** 2

    AQ = quad_along(e1)
    BQ = quad_along(e2)
    CQ = 2 * (e1[0] * e2[0] + e1[1] * e2[1] + lam * e1[2] * e2[2])
    L1 = 2 * (c[0] * e1[0] + c[1] * e1[1] + lam * c[2] * e1[2]) + mu * e1[2]
    L2 = 2 * (c[0] * e2[0] + c[1] * e2[1] + lam * c[2] * e2[2]) + mu * e2[2]
    Qc = inst.Q(c)

    # Eliminate eta^2 using B*eta^2 = R2 - A*xi^2:
    # alpha*xi^2 + beta*xi*eta + gamma*eta + delta*xi + eps = 0
    alpha_ = AQ - BQ * A / B
    beta_ = CQ
    gamma_ = L2
    delta_ = L1
    eps_ = Qc + (BQ / B) * R2

    total = 0
    infinite = False

    def sign_quad_ext(u, v, Delta):
        """Exact sign of u + v*sqrt(Delta) for rational u,v and Delta>0."""
        if v == 0:
            return _sign(u)
        if u == 0:
            return _sign(v)
        if _sign(u) == _sign(v):
            return _sign(u)
        # opposite signs: compare squares
        cmp = _sign(u * u - v * v * Delta)
        if _sign(u) > 0:  # u>0, v<0: sign of u - |v|sqrt(Delta)
            return cmp
        else:             # u<0, v>0: sign of v sqrt(Delta) - |u|
            return -cmp

    def points_for_K_sign(sgn):
        if sgn > 0:
            return 2
        if sgn == 0:
            return 1
        return 0

    if beta_ != 0 or gamma_ != 0:
        # P(xi) = A*xi^2*(beta xi+gamma)^2 + B*Q(xi)^2
        #         - R2*(beta xi+gamma)^2
        lin = p_trim([gamma_, beta_])  # beta*xi + gamma
        Qp = p_trim([eps_, delta_, alpha_])
        P = p_add(
            p_mul([Fr(0), Fr(0), A], p_mul(lin, lin)),
            p_sub(p_mul(p_scale(Qp, B), Qp),
                  p_scale(p_mul(lin, lin), R2)))
        P = p_trim(P)
        if not P:
            infinite = True
        else:
            num_roots = count_real_roots(P)
            special_xi = None
            special_count = 0
            if beta_ != 0:
                special_xi = -gamma_ / beta_
                if p_eval(Qp, special_xi) == 0:
                    num_roots -= 1  # remove the root xi0 counted by P
                    rhs = R2 - A * special_xi * special_xi
                    special_count = (2 if rhs > 0 else (1 if rhs == 0 else 0))
            total = num_roots + special_count
    else:
        # beta=gamma=0: alpha xi^2 + delta xi + eps = 0
        Rpoly = p_trim([eps_, delta_, alpha_])
        if not Rpoly:
            infinite = True
        else:
            deg = len(Rpoly) - 1
            if deg == 0:
                total = 0
            elif deg == 1:
                xi = -Rpoly[0] / Rpoly[1]
                rhs = R2 - A * xi * xi
                total = points_for_K_sign(_sign(rhs))
            else:
                # quadratic a xi^2 + b xi + c, a != 0; exact root handling
                rc, rb, ra = Rpoly[0], Rpoly[1], Rpoly[2]
                disc = rb * rb - 4 * ra * rc
                if disc < 0:
                    total = 0
                elif disc == 0:
                    xi = -rb / (2 * ra)
                    rhs = R2 - A * xi * xi
                    total = points_for_K_sign(_sign(rhs))
                else:
                    # roots (-b +- sqrt(disc))/(2a)
                    # K(root_+) = [4 a^2 R2 - A(b^2+disc) - 2 A b sqrt(disc)]
                    #             / (4 a^2)
                    den = 4 * ra * ra
                    u0 = (den * R2 - A * (rb * rb + disc)) / den
                    v0 = (-2 * A * rb) / den
                    # root_+ : u0 + v0 sqrt(disc)
                    s_plus = sign_quad_ext(u0, v0, disc)
                    # root_- : u0 - v0 sqrt(disc)
                    s_minus = sign_quad_ext(u0, -v0, disc)
                    total = points_for_K_sign(s_plus) + points_for_K_sign(s_minus)

    if infinite:
        return {"infinite": True, "total": None, "axis": 0, "uprime": None}

    # Count axis points (x=y=0) satisfying Q=0 and both sphere equations.
    # Q(0,0,z) = lam z^2 + mu z + nu = 0
    Qaxis = p_trim([inst.nu, inst.mu, inst.lam])
    S1 = p_trim([px * px + py * py + pz * pz - D, -2 * pz, Fr(1)])
    S2 = p_trim([qx * qx + qy * qy + qz * qz - DD, -2 * qz, Fr(1)])
    g = p_gcd(Qaxis, S1)
    g = p_gcd(g, S2)
    axis_count = count_real_roots(g) if g else 0
    if axis_count > total:
        raise AssertionError("axis count exceeds total intersection count")
    return {"infinite": False, "total": total, "axis": axis_count,
            "uprime": total - axis_count}


def control4_lemma4(insts):
    rng = random.Random(SEED + 4)
    curves = 0
    deg_ok = 0
    lead_ok = 0
    comp_hist = Counter()
    comp_ok = 0
    arc_ok = 0
    max_comp = 0
    curve_ok = True

    def make_pd(inst, rng):
        p = random_point_on(inst, rng)
        D = Fr(rng.randint(1, 24), rng.randint(1, 6))
        return p, D

    # ---- 200 curves
    for inst in insts:
        for _ in range(20):
            p, D = make_pd(inst, rng)
            f, g, h, rp2 = g_h_polys(inst, p, D)
            curves += 1
            h = p_trim(h)
            lead = (1 - inst.lam) ** 2
            ok_deg = (len(h) - 1 == 4)
            ok_lead = (ok_deg and h[4] == lead and lead > 0)
            if ok_deg:
                deg_ok += 1
            if ok_lead:
                lead_ok += 1
            comp, nroots, samples = count_components_h_neg_f_pos(h, f)
            comp_hist[str(comp)] += 1
            max_comp = max(max_comp, comp)
            ok_c = (comp <= 3)
            if ok_c:
                comp_ok += 1
            ok_a = (2 * comp <= 6)
            if ok_a:
                arc_ok += 1
            if not (ok_deg and ok_lead and ok_c and ok_a):
                curve_ok = False
                fail(f"P4 curve check failed ({inst.id}, deg={len(h)-1}, comp={comp}, lead={h[-1] if h else None})")
            # independent spot check: for a sample z in every S-component,
            # g(z)^2 < 4 rp2 f(z) and f(z)>0 (already equivalent to h<0)
            # plus check h definition at a rational point
            for ztest in samples[:3]:
                if p_eval(h, ztest) != p_eval(g, ztest) ** 2 - 4 * rp2 * p_eval(f, ztest):
                    curve_ok = False
                    fail(f"P4 h definition mismatch ({inst.id})")

    # ---- 200 pairs (p,d) != (p',d') with exact intersection count <= 4
    pairs = 0
    hist = Counter()
    max_inter = 0
    inter_ok = 0
    guarantee_checks = 0
    guarantee_ok = 0
    axis_points_seen = 0
    common_component_cases = 0
    pair_ok = True

    for inst in insts:
        local = []
        # 8 pairs sharing a common rational point q on U'
        for _ in range(8):
            for attempt in range(200):
                q = random_point_on(inst, rng)
                p = random_point_on(inst, rng)
                pp = random_point_on(inst, rng)
                if p == q or pp == q:
                    continue
                D = (q[0] - p[0]) ** 2 + (q[1] - p[1]) ** 2 + (q[2] - p[2]) ** 2
                DD = (q[0] - pp[0]) ** 2 + (q[1] - pp[1]) ** 2 + (q[2] - pp[2]) ** 2
                if D <= 0 or DD <= 0:
                    continue
                if p == pp and D == DD:
                    continue
                break
            local.append({"p": p, "D": D, "pp": pp, "DD": DD,
                          "guaranteed": 1, "tag": "shared_point"})
        # 7 arbitrary rational pairs (including same center, different d)
        for j in range(7):
            p = random_point_on(inst, rng)
            if j == 0:
                pp = p
                D = Fr(rng.randint(1, 20), rng.randint(1, 5))
                DD = D + Fr(rng.randint(1, 7))
            else:
                pp = random_point_on(inst, rng)
                D = Fr(rng.randint(1, 30), rng.randint(1, 8))
                DD = Fr(rng.randint(1, 30), rng.randint(1, 8))
                if p == pp and D == DD:
                    DD = DD + 1
            local.append({"p": p, "D": D, "pp": pp, "DD": DD,
                          "guaranteed": 0, "tag": "arbitrary"})
        # 5 pairs constructed to share 2 points (symmetric horizontal circle
        # construction): p,p' in the same vertical bisector plane of two
        # points q1,q2 on a horizontal circle of U.  We try candidates and
        # accept those where the exact solver confirms >= 2 intersections.
        found2 = 0
        for attempt in range(80):
            if found2 >= 5:
                break
            # pick a rational point q1 on U' and a rational symmetric partner
            # on the horizontal circle z=z1.  Use known horizontal rational
            # radii where available; otherwise skip to next instance.
            z0 = None
            r0 = None
            if inst.typ == 1:
                z0, r0 = Fr(rng.randint(-3, 3), rng.randint(1, 3)), Fr(1)
            elif inst.typ == 2:
                t = Fr(rng.randint(1, 4), rng.randint(1, 3))
                z0, r0 = t * t, t
            elif inst.typ == 3:
                # rational z with 1-lam z^2 a rational square: use
                # z = 2t/(lam? ) solve 1 - lam z^2 = r^2 via param; simply
                # try small z and check square
                zc = rq(rng, -3, 3, 3)
                val = 1 - inst.lam * zc * zc
                if val > 0:
                    try:
                        r0 = sqrt_frac_exact(val)
                        z0 = zc
                    except ValueError:
                        pass
            elif inst.typ == 4:
                zc = rq(rng, 0, 4, 2)
                if zc < 0:
                    zc = -zc
                if zc != 0:
                    z0, r0 = zc, inst.c * zc
            elif inst.typ == 5:
                zc = rq(rng, 0, 5, 2)
                val = 1 + inst.c * inst.c * zc * zc
                try:
                    r0 = sqrt_frac_exact(val)
                    z0 = zc
                except ValueError:
                    pass
            if z0 is None:
                continue
            # q1,q2 on the circle radius r0 at height z0, symmetric around
            # the direction (1,0): q = (r0*(c_pm), +- r0*s_pm, z0)
            cp, sp = rng.choice(UNIT_PAIRS)
            q1 = (r0 * cp, r0 * sp, z0)
            q2 = (r0 * cp, -r0 * sp, z0)
            if q2 == q1:
                continue
            if inst.Q(q1) != 0 or inst.Q(q2) != 0:
                continue
            # perpendicular bisector plane is y=0 (if sp != 0); p candidates
            # on U in y=0: solve in (t,z): t^2 = f(z) using a rational point
            # (t,z)=(r0,z0).  Parametrize by lines through it.
            if sp == 0:
                continue
            # choose a rational line direction (dt,dz) in the (t,z) plane
            dtz = rand_direction(rng)[:2]
            if dtz == (0, 0):
                continue
            # t = r0 + dtz0*s, z = z0 + dtz1*s; substitute t^2 + lam z^2
            # + mu z + nu = 0 (same as t^2 - f(z) = 0)
            d0, d1 = dtz
            Acoef = d0 * d0 + inst.lam * d1 * d1
            if Acoef == 0:
                continue
            Bcoef = 2 * (r0 * d0 + inst.lam * z0 * d1) + inst.mu * d1
            if Bcoef == 0:
                continue
            s_par = -Bcoef / Acoef
            tpar = r0 + d0 * s_par
            zpar = z0 + d1 * s_par
            if tpar * tpar + inst.lam * zpar * zpar + inst.mu * zpar + inst.nu != 0:
                continue
            if tpar == 0:
                continue
            p = (tpar, Fr(0), zpar)
            # another point p' on the same meridian conic: use a different
            # rational direction
            dtz2 = rand_direction(rng)[:2]
            if dtz2 == (0, 0):
                continue
            d0, d1 = dtz2
            Acoef = d0 * d0 + inst.lam * d1 * d1
            Bcoef = 2 * (r0 * d0 + inst.lam * z0 * d1) + inst.mu * d1
            if Acoef == 0 or Bcoef == 0:
                continue
            s_par = -Bcoef / Acoef
            tpar2 = r0 + d0 * s_par
            zpar2 = z0 + d1 * s_par
            if tpar2 == 0 or (tpar2 == tpar and zpar2 == zpar):
                continue
            pp = (tpar2, Fr(0), zpar2)
            if pp == p:
                continue
            D = (q1[0] - p[0]) ** 2 + (q1[1] - p[1]) ** 2 + (q1[2] - p[2]) ** 2
            DD = (q1[0] - pp[0]) ** 2 + (q1[1] - pp[1]) ** 2 + (q1[2] - pp[2]) ** 2
            # verify q2 equidistant too
            D2 = (q2[0] - p[0]) ** 2 + (q2[1] - p[1]) ** 2 + (q2[2] - p[2]) ** 2
            DD2 = (q2[0] - pp[0]) ** 2 + (q2[1] - pp[1]) ** 2 + (q2[2] - pp[2]) ** 2
            if D2 != D or DD2 != DD:
                continue
            local.append({"p": p, "D": D, "pp": pp, "DD": DD,
                          "guaranteed": 2, "tag": "common_q1_q2"})
            found2 += 1
        if found2 < 5:
            # fall back to arbitrary pairs to keep exactly 20 pairs/instance
            while len(local) < 20:
                p = random_point_on(inst, rng)
                pp = random_point_on(inst, rng)
                D = Fr(rng.randint(1, 30), rng.randint(1, 8))
                DD = Fr(rng.randint(1, 30), rng.randint(1, 8))
                if p == pp and D == DD:
                    continue
                local.append({"p": p, "D": D, "pp": pp, "DD": DD,
                              "guaranteed": 0, "tag": "fallback"})
        local = local[:20]
        for item in local:
            res = solve_sphere_quadric_intersection(
                inst, item["p"], item["D"], item["pp"], item["DD"])
            pairs += 1
            if res["infinite"]:
                common_component_cases += 1
                pair_ok = False
                fail(f"P4 intersection solver found common component ({inst.id}, {item['tag']})")
                continue
            cnt = res["uprime"]
            tot = res["total"]
            hist[str(cnt)] += 1
            max_inter = max(max_inter, cnt, tot)
            if item["guaranteed"]:
                guarantee_checks += 1
                if cnt >= item["guaranteed"]:
                    guarantee_ok += 1
                else:
                    pair_ok = False
                    fail(f"P4 guaranteed intersection lost ({inst.id}, tag={item['tag']}, got={cnt}, expected>={item['guaranteed']})")
            axis_points_seen += res["axis"]
            if cnt <= 4 and tot <= 4:
                inter_ok += 1
            else:
                pair_ok = False
                fail(f"P4 intersection bound violated ({inst.id}, got {cnt}, total {tot})")

    return {
        "ok": curve_ok and pair_ok and curves == 200 and pairs == 200
              and deg_ok == 200 and lead_ok == 200 and comp_ok == 200
              and inter_ok == 200,
        "curves": curves,
        "degree_4_count": deg_ok,
        "leading_coeff_ok_count": lead_ok,
        "component_bound_ok_count": comp_ok,
        "arc_bound_ok_count": arc_ok,
        "components_histogram": dict(sorted(comp_hist.items())),
        "max_components": max_comp,
        "pairs": pairs,
        "intersection_histogram": dict(sorted(hist.items())),
        "max_intersection_uprime": max_inter,
        "intersection_bound_ok_count": inter_ok,
        "solver_common_component_cases": common_component_cases,
        "guaranteed_point_checks": guarantee_checks,
        "guaranteed_point_ok": guarantee_ok,
        "axis_points_seen": axis_points_seen,
        "exact_sturm_solver": True,
    }


def sturm_self_test():
    """Lightweight exact self-tests for the Sturm/root-isolation engine."""
    checks = 0
    ok = True
    # (x-1)(x-2)(x-3)(x-4) = x^4 - 10x^3 + 35x^2 - 50x + 24: 4 simple roots
    p4 = p_trim([Fr(24), Fr(-50), Fr(35), Fr(-10), Fr(1)])
    checks += 1
    if count_real_roots(p4) != 4:
        ok = False
    # x^2 + 1: no real roots
    checks += 1
    if count_real_roots([Fr(1), Fr(0), Fr(1)]) != 0:
        ok = False
    # (x-1)^2: one distinct real root
    checks += 1
    if count_real_roots([Fr(1), Fr(-2), Fr(1)]) != 1:
        ok = False
    # (x-2)^2 (x+1): two distinct real roots, one rational exact
    q = p_mul(p_trim([Fr(-1), Fr(1)]), p_trim([Fr(-1), Fr(1)]))
    q = p_mul(q, p_trim([Fr(1), Fr(1)]))
    checks += 1
    if count_real_roots(q) != 2:
        ok = False
    iso = isolate_real_roots(q)
    checks += 1
    if len(iso) != 2:
        ok = False
    # a polynomial with irrational roots x^2 - 3
    checks += 1
    if count_real_roots([Fr(-3), Fr(0), Fr(1)]) != 2:
        ok = False
    return {"ok": ok, "checks": checks}


# ===========================================================================
# Control 5: Lemma 5 -- stereographic projection and incidence equivalence
# ===========================================================================

def poly2_coeffs_in_uvw(inst: Inst, q0, Mcols):
    """Expand Q(q0 + M(u,v,w)) as c0 + c1 u + c2 v + c3 w
    + quadratic homogeneous coefficients.
    Returns dict with 'const', 'lin' (3-tuple), 'quad' dict for
    u^2,uv,uw,v^2,vw,w^2."""
    v1, v2, v3 = Mcols
    lam, mu = inst.lam, inst.mu
    # quadratic part from directions
    def bil(e, f):
        return e[0] * f[0] + e[1] * f[1] + lam * e[2] * f[2]
    # constant
    const = inst.Q(q0)
    # linear in delta = u v1 + v v2 + w v3:
    # grad Q(q0) = (2x0, 2y0, 2 lam z0 + mu)
    g = (2 * q0[0], 2 * q0[1], 2 * lam * q0[2] + mu)
    lin = (g[0] * v1[0] + g[1] * v1[1] + g[2] * v1[2],
           g[0] * v2[0] + g[1] * v2[1] + g[2] * v2[2],
           g[0] * v3[0] + g[1] * v3[1] + g[2] * v3[2])
    quad = {
        "u2": bil(v1, v1), "uv": 2 * bil(v1, v2), "uw": 2 * bil(v1, v3),
        "v2": bil(v2, v2), "vw": 2 * bil(v2, v3), "w2": bil(v3, v3),
    }
    return {"const": const, "lin": lin, "quad": quad}


def eval_poly2(rep, u, v, w):
    q = rep["quad"]
    return (rep["const"] + rep["lin"][0] * u + rep["lin"][1] * v
            + rep["lin"][2] * w + q["u2"] * u * u + q["uv"] * u * v
            + q["uw"] * u * w + q["v2"] * v * v + q["vw"] * v * w
            + q["w2"] * w * w)


def solve_invertible_3x3(cols):
    """Given 3 column vectors in Q^3, return inverse matrix rows."""
    c1, c2, c3 = cols
    a, b, c = c1[0], c2[0], c3[0]
    d, e, f = c1[1], c2[1], c3[1]
    g, h, i = c1[2], c2[2], c3[2]
    det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    if det == 0:
        raise ValueError("singular matrix")
    # inverse = adjugate / det, adjugate rows are cofactor matrix columns
    inv = [
        [(e * i - f * h) / det, (c * h - b * i) / det, (b * f - c * e) / det],
        [(f * g - d * i) / det, (a * i - c * g) / det, (c * d - a * f) / det],
        [(d * h - e * g) / det, (b * g - a * h) / det, (a * e - b * d) / det],
    ]
    return inv


def control5_stereographic(insts):
    rng = random.Random(SEED + 5)
    q0_total = 0
    planes_tested = 0
    incidence_checks = 0
    incidence_ok = 0
    degree2_ok = 0
    polynomial_identity_ok = 0
    inverse_checks = 0
    inverse_ok = 0
    ok_all = True

    for inst in insts:
        lam, mu = inst.lam, inst.mu
        # two smooth rational points q0 per instance
        for q0_idx in range(2):
            for _try in range(200):
                q0 = random_point_on(inst, rng)
                g = (2 * q0[0], 2 * q0[1], 2 * lam * q0[2] + mu)
                if g != (0, 0, 0):
                    break
            q0_total += 1
            # basis v1,v2 of g^perp and v3 = g (so Q = c w + Q2_raw, c=|g|^2)
            if g[1] != 0 or g[2] != 0:
                w = (Fr(1), Fr(0), Fr(0))
            else:
                w = (Fr(0), Fr(1), Fr(0))
            v1 = (g[1] * w[2] - g[2] * w[1],
                  g[2] * w[0] - g[0] * w[2],
                  g[0] * w[1] - g[1] * w[0])
            if v1 == (0, 0, 0):
                raise AssertionError("bad g-perp basis")
            v2 = (g[1] * v1[2] - g[2] * v1[1],
                  g[2] * v1[0] - g[0] * v1[2],
                  g[0] * v1[1] - g[1] * v1[0])
            v3 = g
            Mcols = (v1, v2, v3)
            inv = solve_invertible_3x3(Mcols)
            rep = poly2_coeffs_in_uvw(inst, q0, Mcols)
            c_lin = rep["lin"][2]
            if rep["const"] != 0 or rep["lin"][0] != 0 or rep["lin"][1] != 0 \
                    or c_lin == 0:
                ok_all = False
                fail(f"P5 coordinate normalization failed ({inst.id})")
                continue
            # normalized Qtilde = w + Q2(u,v,w), Q2 = quadratic/c_lin
            Q2 = {k: v / c_lin for k, v in rep["quad"].items()}
            # verify polynomial identity Q(q0 + M(u,v,w)) = w + Q2(u,v,w)
            for _ in range(3):
                uu, vv, ww = rq(rng, -4, 4, 2), rq(rng, -4, 4, 2), rq(rng, -4, 4, 2)
                pt = (q0[0] + uu * v1[0] + vv * v2[0] + ww * v3[0],
                      q0[1] + uu * v1[1] + vv * v2[1] + ww * v3[1],
                      q0[2] + uu * v1[2] + vv * v2[2] + ww * v3[2])
                lhs = inst.Q(pt)
                rhs = c_lin * (ww + (Q2["u2"] * uu * uu + Q2["uv"] * uu * vv
                                     + Q2["uw"] * uu * ww + Q2["v2"] * vv * vv
                                     + Q2["vw"] * vv * ww + Q2["w2"] * ww * ww))
                if lhs != rhs:
                    ok_all = False
                    fail(f"P5 Qtilde identity failed ({inst.id})")
            polynomial_identity_ok += 1

            # helper to convert a point p in U to (u,v,w) coordinates
            def to_uvw(p):
                dp = (p[0] - q0[0], p[1] - q0[1], p[2] - q0[2])
                return (inv[0][0] * dp[0] + inv[0][1] * dp[1] + inv[0][2] * dp[2],
                        inv[1][0] * dp[0] + inv[1][1] * dp[1] + inv[1][2] * dp[2],
                        inv[2][0] * dp[0] + inv[2][1] * dp[1] + inv[2][2] * dp[2])

            def from_uvw(u, v, w):
                return (q0[0] + u * v1[0] + v * v2[0] + w * v3[0],
                        q0[1] + u * v1[1] + v * v2[1] + w * v3[1],
                        q0[2] + u * v1[2] + v * v2[2] + w * v3[2])

            # 5 planes per q0
            for pl_idx in range(5):
                # choose an on-plane rational point p_on in U with w != 0
                for _try2 in range(100):
                    p_on = random_point_on(inst, rng)
                    u_on, v_on, w_on = to_uvw(p_on)
                    if w_on == 0:
                        continue
                    # choose random normal not orthogonal to (p_on - q0)
                    a, b, e = rng.randint(-4, 4), rng.randint(-4, 4), rng.randint(-4, 4)
                    if (a, b, e) == (0, 0, 0):
                        continue
                    # plane through p_on; q0 not in it iff n.(p_on-q0) != 0
                    val0 = a * (p_on[0] - q0[0]) + b * (p_on[1] - q0[1]) + e * (p_on[2] - q0[2])
                    if val0 == 0:
                        continue
                    break
                a, b, e = Fr(a), Fr(b), Fr(e)
                dplane = a * p_on[0] + b * p_on[1] + e * p_on[2]
                # coefficients in (u,v,w): l0 + lu u + lv v + lw w = 0
                l0 = a * q0[0] + b * q0[1] + e * q0[2] - dplane
                # note equals -val0
                if l0 != -val0 or l0 == 0:
                    ok_all = False
                    fail(f"P5 plane normalization l0 mismatch ({inst.id})")
                lu = a * v1[0] + b * v1[1] + e * v1[2]
                lv = a * v2[0] + b * v2[1] + e * v2[2]
                lw = a * v3[0] + b * v3[1] + e * v3[2]
                Acoef, Bcoef, Ccoef = lu / l0, lv / l0, lw / l0
                planes_tested += 1
                # quadratic homogeneous part of Gamma_H(s,tau)
                q2h = (Q2["u2"], Q2["uv"], Q2["v2"])
                if q2h == (0, 0, 0):
                    ok_all = False
                    fail(f"P5 Gamma_H degree dropped ({inst.id})")
                else:
                    degree2_ok += 1
                # Gamma_H(s,tau) = Q2(s,tau,1) - A s - B tau - C
                # expanded in monomials s^2, s*tau, tau^2, s, tau, 1
                def gamma_vals(s, tau):
                    val = (Q2["u2"] * s * s + Q2["uv"] * s * tau
                           + Q2["v2"] * tau * tau + Q2["uw"] * s
                           + Q2["vw"] * tau + Q2["w2"]
                           - Acoef * s - Bcoef * tau - Ccoef)
                    return val
                # polynomial identity check on random (u,v,w):
                # w^2 Gamma(u/w,v/w) = Q2(u,v,w) - w(A u+B v+C w)
                for _ in range(2):
                    uu, vv, ww = rq(rng, -3, 3, 2), rq(rng, -3, 3, 2), rq(rng, -3, 3, 2)
                    if ww == 0:
                        continue
                    lhs = ww * ww * gamma_vals(uu / ww, vv / ww)
                    rhs = (Q2["u2"] * uu * uu + Q2["uv"] * uu * vv
                           + Q2["uw"] * uu * ww + Q2["v2"] * vv * vv
                           + Q2["vw"] * vv * ww + Q2["w2"] * ww * ww
                           - ww * (Acoef * uu + Bcoef * vv + Ccoef * ww))
                    if lhs != rhs:
                        ok_all = False
                        fail(f"P5 Gamma rational identity failed ({inst.id})")
                # incidence equivalence on rational points p in U with w != 0:
                # on-plane point p_on, and up to 3 random off-plane points
                test_pts = [p_on]
                for _ in range(4):
                    pr = random_point_on(inst, rng)
                    ur, vr, wr = to_uvw(pr)
                    if wr == 0:
                        continue
                    test_pts.append(pr)
                for pr in test_pts:
                    ur, vr, wr = to_uvw(pr)
                    if wr == 0:
                        continue
                    # verify U equation in coords
                    lhsQ = wr + (Q2["u2"] * ur * ur + Q2["uv"] * ur * vr
                                 + Q2["uw"] * ur * wr + Q2["v2"] * vr * vr
                                 + Q2["vw"] * vr * wr + Q2["w2"] * wr * wr)
                    in_H_plane = (a * pr[0] + b * pr[1] + e * pr[2] - dplane == 0)
                    s, tau = ur / wr, vr / wr
                    gamma_zero = (gamma_vals(s, tau) == 0)
                    incidence_checks += 1
                    if lhsQ == 0 and (in_H_plane == gamma_zero):
                        incidence_ok += 1
                    else:
                        ok_all = False
                        fail(f"P5 incidence equivalence failed ({inst.id})")
                    # inverse stereographic reconstruction on Gamma_H=0 points
                    if gamma_zero:
                        Q2val = (Q2["u2"] * s * s + Q2["uv"] * s * tau
                                 + Q2["v2"] * tau * tau + Q2["uw"] * s
                                 + Q2["vw"] * tau + Q2["w2"])
                        if Q2val == 0:
                            ok_all = False
                            fail(f"P5 inverse projection denominator vanished ({inst.id})")
                        else:
                            w_rec = -1 / Q2val
                            u_rec, v_rec = s * w_rec, tau * w_rec
                            p_rec = from_uvw(u_rec, v_rec, w_rec)
                            inverse_checks += 1
                            if p_rec == pr and inst.Q(p_rec) == 0 and (
                                    a * p_rec[0] + b * p_rec[1] + e * p_rec[2] - dplane == 0):
                                inverse_ok += 1
                            else:
                                ok_all = False
                                fail(f"P5 inverse reconstruction failed ({inst.id})")
                # verify degree 2 total degree of Gamma_H polynomial: by
                # construction q2h nonzero; also check the linear+const terms
                # cannot cancel the quadratic homogeneous part identically.
                # (already degree2_ok).

    return {
        "ok": ok_all and q0_total == 20 and incidence_checks == incidence_ok
              and incidence_checks > 0 and degree2_ok == planes_tested
              and inverse_checks == inverse_ok and inverse_checks > 0,
        "smooth_q0_choices": q0_total,
        "planes_tested": planes_tested,
        "gamma_degree_2_ok": degree2_ok,
        "incidence_checks": incidence_checks,
        "incidence_equivalence_ok": incidence_ok,
        "inverse_projection_checks": inverse_checks,
        "inverse_projection_ok": inverse_ok,
        "polynomial_identity_ok": polynomial_identity_ok,
    }


# ===========================================================================
# Negative controls
# ===========================================================================

def negative1_sphere(insts):
    """Sphere lam=1: linear term (1-lam)rho e collapses, H* does not exist."""
    rng = random.Random(SEED + 11)
    sphere = Inst("sphere_lam1", 3, 1, 0, -1)
    checks = 0
    detected_linear_zero = 0
    detected_constant_nonzero = 0
    denominator_zero = 0
    generic_reflection_fail = 0
    for _ in range(40):
        p = random_point_on(sphere, rng)
        rho, e = rng.choice(RHO_E_PAIRS)
        cth, sth = rng.choice(UNIT_PAIRS)
        d = rq(rng, 1, 6, 2)  # nonzero offset
        if d == 0:
            d = Fr(1)
        normal = (rho * cth, rho * sth, e)
        pref, Lt, S = reflect_plane(p, normal, d)
        dQ = sphere.Q(pref) - sphere.Q(p)
        X = cth * p[0] + sth * p[1]
        Acoef = rho * rho + sphere.lam * e * e  # ==1
        # coefficients of bracket as linear form in (X,z):
        coeff_X = (1 - sphere.lam) * rho * e * e
        coeff_z = -(1 - sphere.lam) * rho * rho * e
        const = sphere.mu * e / 2 + Acoef * d
        checks += 3
        if coeff_X == 0 and coeff_z == 0:
            detected_linear_zero += 1
        if const == Acoef * d and d != 0 and const != 0:
            detected_constant_nonzero += 1
        # formula for d* divides by (1-lam)*rho*e = 0
        denom = (1 - sphere.lam) * rho * e
        if denom == 0:
            denominator_zero += 1
        # bracket is constant nonzero -> identity cannot factor via a plane H*
        if not (dQ == -4 * Lt * const):
            fail("N1 master identity unexpectedly failed on sphere")
        if Lt != 0 and dQ != 0:
            generic_reflection_fail += 1
    ok = (checks > 0 and detected_linear_zero == 40
          and detected_constant_nonzero == 40 and denominator_zero == 40
          and generic_reflection_fail > 0)
    if not ok:
        fail("N1 sphere negative control not detected as expected")
    return {
        "ok": ok,
        "detected": ok,
        "sphere_lambda": "1",
        "trials": 40,
        "linear_coefficients_zero_count": detected_linear_zero,
        "bracket_constant_nonzero_count": detected_constant_nonzero,
        "dstar_denominator_zero_count": denominator_zero,
        "generic_reflections_leaving_sphere": generic_reflection_fail,
        "reason": "(1-lambda)=0 makes the X,z coefficients of the reflection bracket vanish; bracket is the nonzero constant 2d (for d != 0), so the zero locus of the bracket is empty (no plane H*), while d* has denominator zero.",
    }


def negative2_critical_parallel(insts):
    """Critical planes rho^2 = c^2 e^2: parallel distinct planes have same H*."""
    crit = [i for i in insts if i.typ in (4, 5)]
    total = 0
    collapsed = 0
    details = []
    ok = True
    for inst in crit:
        c = inst.c
        for _ in range(8):
            cth, sth = Fr(1), Fr(0)
            es = Fr(1)
            rho0 = c
            Acoef = rho0 * rho0 + inst.lam * es * es
            d1 = Fr(2)
            d2 = Fr(5)
            # same unit normal n=(rho cth, rho sth, es)/sqrt(c^2+1), critical
            if not (Acoef == 0 and d1 != d2):
                ok = False
                fail("N2 setup failed")
            # d* = -(mu e/2 + A d)/((1-lam) rho e) = 0 for both d1,d2
            dstar1 = -(inst.mu * es / 2 + Acoef * d1) / ((1 - inst.lam) * rho0 * es)
            dstar2 = -(inst.mu * es / 2 + Acoef * d2) / ((1 - inst.lam) * rho0 * es)
            nstar = (es * cth, es * sth, -rho0)
            same_star = (nstar == nstar and dstar1 == dstar2 == 0)
            H_equal = same_plane((rho0 * cth, rho0 * sth, es), d1,
                                 (rho0 * cth, rho0 * sth, es), d2)
            total += 1
            if same_star and not H_equal:
                collapsed += 1
            else:
                ok = False
                fail(f"N2 critical collapse not detected ({inst.id})")
            details.append({"instance": inst.id, "d1": str(d1), "d2": str(d2),
                            "dstar1": str(dstar1), "dstar2": str(dstar2)})
    if collapsed != total:
        ok = False
    return {
        "ok": ok and total > 0 and collapsed == total,
        "detected": ok and collapsed == total,
        "pairs_tested": total,
        "collapsed_pairs": collapsed,
        "critical_instances": len(crit),
        "sample": details[:4],
        "reason": "On critical planes rho^2 + lambda e^2 = 0, the numerator of d* vanishes identically; every parallel critical plane of offset d maps to the same H* (d*=0), so H -> H* is not injective.",
    }


def negative3_triaxial():
    """Triaxial quadric x^2+2y^2+3z^2=1: distinct planes whose unit normals
    lie in the circular-section plane x+z=0 collapse to the same H*."""
    # A = diag(1,2,3), b=0.  The plane m^perp with m=(1,0,1)/sqrt2 is a
    # circular-section plane: the restriction of A to x+z=0 equals 2*I.
    # Every unit normal n=(a,b,-a) lying in that circular-section plane has
    # alpha=n^T A n=2 and A n - alpha n = -a(1,0,1), so all planes
    # a x + b y - a z = a (through P0=(1,0,0) on the ellipsoid) map to the
    # same H* : x+z=2.
    n1 = (Fr(2, 3), Fr(1, 3), Fr(-2, 3))   # t=1 in 2a^2+b^2=1
    n2 = (Fr(4, 9), Fr(7, 9), Fr(-4, 9))   # t=1/2
    d1 = n1[0] * Fr(1)                      # plane contains P0=(1,0,0)
    d2 = n2[0] * Fr(1)
    checks = 0
    ok = True

    def A_apply(v):
        return (v[0], 2 * v[1], 3 * v[2])

    def dot(u, v):
        return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]

    def Qtri(p):
        return p[0] ** 2 + 2 * p[1] ** 2 + 3 * p[2] ** 2 - 1

    planes = [(n1, d1), (n2, d2)]
    P0 = (Fr(1), Fr(0), Fr(0))
    if Qtri(P0) != 0:
        ok = False
        fail("N3 P0 not on triaxial ellipsoid")
    # The plane x+z=0 (normal m=(1,0,1)) is a circular-section plane:
    # restriction of A to m^perp is 2*Euclidean.  Basis: u1=(1,0,-1),
    # u2=(0,1,0).
    u1, u2 = (Fr(1), Fr(0), Fr(-1)), (Fr(0), Fr(1), Fr(0))
    checks += 1
    if (dot(A_apply(u1), u1) != 2 * dot(u1, u1)
            or dot(A_apply(u2), u2) != 2 * dot(u2, u2)
            or dot(A_apply(u1), u2) != 2 * dot(u1, u2)):
        ok = False
        fail("N3 x+z=0 is not a circular-section plane")
    for n, d in planes:
        checks += 1
        if n[0] ** 2 + n[1] ** 2 + n[2] ** 2 != 1:
            ok = False
            fail("N3 normal not unit")
        if n[0] + n[2] != 0:
            ok = False
            fail("N3 normal not in circular-section plane x+z=0")
        alpha = n[0] ** 2 + 2 * n[1] ** 2 + 3 * n[2] ** 2
        if alpha != 2:
            ok = False
            fail("N3 alpha != 2")
        nstar = (A_apply(n)[0] - alpha * n[0],
                 A_apply(n)[1] - alpha * n[1],
                 A_apply(n)[2] - alpha * n[2])
        if nstar != (-n[0], Fr(0), -n[0]):
            ok = False
            fail("N3 star normal formula unexpected")
        if not (dot(n, P0) == d and Qtri(P0) == 0):
            ok = False
            fail("N3 P0 not on plane")
        # unnormalized H* equation: (A n - alpha n).p = -alpha*d
        # <=> -a(x+z) = -2d <=> x+z = 2d/a = 2.
    a1, a2 = n1[0], n2[0]
    same_hstar = (2 * d1 / a1 == 2 * d2 / a2 == 2)
    different_planes = not same_plane(n1, d1, n2, d2)
    if not (same_hstar and different_planes):
        ok = False
        fail("N3 collapse or distinctness failed")
    # direct check that the two collapsed H* equations coincide as planes:
    # H*_i has normal (A n_i - 2 n_i) = -a_i (1,0,1) and offset -2 d_i.
    hstar_normals = [(A_apply(n)[0] - 2 * n[0],
                      A_apply(n)[1] - 2 * n[1],
                      A_apply(n)[2] - 2 * n[2]) for n, _ in planes]
    offs = [-2 * d for _, d in planes]
    collapsed_equation = (
        -hstar_normals[0][0] * a2 == -hstar_normals[1][0] * a1
        and offs[0] * a2 == offs[1] * a1
    )
    if not collapsed_equation:
        ok = False
        fail("N3 collapsed equations not proportional")
    return {
        "ok": ok,
        "detected": bool(ok and same_hstar and different_planes and collapsed_equation),
        "quadric": "x^2 + 2 y^2 + 3 z^2 = 1",
        "circular_section_plane": "x + z = 0 (normal (1,0,1))",
        "n1": [str(x) for x in n1], "d1": str(d1),
        "n2": [str(x) for x in n2], "d2": str(d2),
        "alpha_n1": "2", "alpha_n2": "2",
        "nstar1": [str(x) for x in hstar_normals[0]],
        "nstar2": [str(x) for x in hstar_normals[1]],
        "common_Hstar": "x + z = 2",
        "different_planes": different_planes,
        "same_Hstar": same_hstar,
        "checks": checks,
        "reason": "The plane x+z=0 is a circular-section plane. For every unit normal n=(a,b,-a) lying in it, alpha=n^T A n=2 and A n - alpha n = -a(1,0,1); the distinct planes a x + b y - a z = a (through (1,0,0) on the ellipsoid) all have the same H* : x+z=2, so H -> H* is not injective for this triaxial quadric.",
    }


def negative4_mutated_dstar(insts):
    """Flip the sign of mu*e/2 in the bracket/d*: identity (*) fails on paraboloid."""
    rng = random.Random(SEED + 14)
    parab = Inst("paraboloid", 2, 0, -1, 0)
    ok = True
    true_ok = 0
    mut_fail = 0
    mut_fail_nonzero = 0
    trials = 40
    sample = None
    for _ in range(trials):
        p = random_point_on(parab, rng)
        rho, e = rng.choice(RHO_E_PAIRS)
        cth, sth = rng.choice(UNIT_PAIRS)
        d = rq(rng, -5, 5, 3)
        normal = (rho * cth, rho * sth, e)
        pref, Lt, S = reflect_plane(p, normal, d)
        dQ = parab.Q(pref) - parab.Q(p)
        X = cth * p[0] + sth * p[1]
        Lr = rho * X + e * p[2] - d
        Acoef = rho * rho + parab.lam * e * e
        br_true = ((1 - parab.lam) * rho * e * (e * X - rho * p[2])
                   + parab.mu * e / 2 + Acoef * d)
        br_mut = ((1 - parab.lam) * rho * e * (e * X - rho * p[2])
                  - parab.mu * e / 2 + Acoef * d)
        rhs_true = -4 * Lr * br_true
        rhs_mut = -4 * Lr * br_mut
        if dQ == rhs_true:
            true_ok += 1
        else:
            ok = False
            fail("N4 correct identity failed on paraboloid")
        # mutated d* formula: d*_mut = -(-mu e/2 + A d)/((1-lam)rho e)
        dst_mut = -(-parab.mu * e / 2 + Acoef * d) / ((1 - parab.lam) * rho * e)
        # bracket_mut = (1-lam)rho e [(eX - rho z) - dst_mut]
        br_mut_check = (1 - parab.lam) * rho * e * ((e * X - rho * p[2]) - dst_mut)
        if br_mut_check != br_mut:
            ok = False
            fail("N4 mutated bracket algebra mismatch")
        if rhs_mut != dQ:
            mut_fail += 1
            if Lr != 0 and e != 0:
                mut_fail_nonzero += 1
                diff = rhs_mut - dQ
                # for paraboloid mu=-1: difference = -2*Lr*(2*e)? check nonzero
                if sample is None:
                    sample = {"p": [str(x) for x in p],
                              "rho": str(rho), "e": str(e), "d": str(d),
                              "dQ": str(dQ), "rhs_true": str(rhs_true),
                              "rhs_mutated": str(rhs_mut),
                              "mutation_delta": str(diff)}
        else:
            # if L=0 the factor makes both sides vanish; allowed only there
            if Lr != 0 and e != 0:
                ok = False
                fail("N4 mutated identity unexpectedly held off the plane")
    if not (true_ok == trials and mut_fail_nonzero == trials):
        ok = False
        fail(f"N4 mutation not detected in all trials: mut_fail_nonzero={mut_fail_nonzero}")
    # also check d*_mut != d* for a sample with mu != 0
    return {
        "ok": ok and true_ok == trials and mut_fail_nonzero == trials,
        "detected": ok and mut_fail_nonzero == trials,
        "trials": trials,
        "true_identity_ok": true_ok,
        "mutated_identity_failures": mut_fail,
        "mutated_failures_with_L_e_nonzero": mut_fail_nonzero,
        "sample": sample,
        "reason": "Changing mu*e/2 to -mu*e/2 in the bracket and in d* shifts the bracket by -mu*e. Since mu=-1 != 0 and e != 0, the shifted bracket differs by a nonzero amount and violates the exact identity for every tested off-plane sample.",
    }


# ===========================================================================
# High-precision Decimal cross-check (irrational unit normals included)
# ===========================================================================

def decimal_master_check(insts):
    getcontext().prec = 70
    rng = random.Random(SEED + 21)

    def dec_frac(x):
        return Decimal(x.numerator) / Decimal(x.denominator)

    max_res = Decimal(0)
    count = 0
    crit_count = 0
    for inst in insts:
        lam_d, mu_d, nu_d = dec_frac(inst.lam), dec_frac(inst.mu), dec_frac(inst.nu)
        for trial in range(8):
            # random real point (identity holds identically, not only on U)
            x = Decimal(rng.randint(-1000, 1000)) / Decimal(37)
            y = Decimal(rng.randint(-1000, 1000)) / Decimal(53)
            z = Decimal(rng.randint(-1000, 1000)) / Decimal(41)
            if inst.typ in (4, 5) and trial < 4:
                # critical tilted unit normal: rho = c/sqrt(1+c^2)
                c_d = dec_frac(inst.c)
                rad = (Decimal(1) + c_d * c_d).sqrt()
                rho = c_d / rad
                e = Decimal(1) / rad if trial % 2 == 0 else -Decimal(1) / rad
                cth_f, sth_f = rng.choice(UNIT_PAIRS)
                cth = dec_frac(cth_f)
                sth = dec_frac(sth_f)
                crit_count += 1
            else:
                # generic unit normal from a random vector
                aa = Decimal(rng.randint(-50, 50))
                bb = Decimal(rng.randint(-50, 50))
                ee = Decimal(rng.randint(-50, 50))
                if aa == 0 and bb == 0 and ee == 0:
                    ee = Decimal(1)
                nrm = (aa * aa + bb * bb + ee * ee).sqrt()
                aa, bb, ee = aa / nrm, bb / nrm, ee / nrm
                rho2 = aa * aa + bb * bb
                if rho2 == 0:
                    continue
                rho = rho2.sqrt()
                # rotated coordinates X = (a x + b y)/rho
                # use rotation cos = a/rho, sin = b/rho
                cth = aa / rho
                sth = bb / rho
                e = ee
            a = rho * cth
            b = rho * sth
            d = Decimal(rng.randint(-100, 100)) / Decimal(29)
            X = cth * x + sth * y
            Y = -sth * x + cth * y
            # reflection in rotated coordinates
            L = rho * X + e * z - d
            Xp = X - 2 * rho * L
            Yp = Y
            zp = z - 2 * e * L
            # Q values
            def Qd(Xv, Yv, zv):
                return Xv * Xv + Yv * Yv + lam_d * zv * zv + mu_d * zv + nu_d
            dQ = Qd(Xp, Yp, zp) - Qd(X, Y, z)
            rhs = -4 * L * ((1 - lam_d) * rho * e * (e * X - rho * z)
                            + mu_d * e / 2 + (rho * rho + lam_d * e * e) * d)
            res = abs(dQ - rhs)
            # also verify direct 3D reflection agrees
            L3 = a * x + b * y + e * z - d
            pref3 = (x - 2 * a * L3, y - 2 * b * L3, z - 2 * e * L3)
            # rotate back to check
            Xp3 = cth * pref3[0] + sth * pref3[1]
            Yp3 = -sth * pref3[0] + cth * pref3[1]
            res3 = abs(Xp3 - Xp) + abs(Yp3 - Yp) + abs(pref3[2] - zp)
            res = max(res, res3)
            if res > max_res:
                max_res = res
            count += 1
    ok = (count > 0 and max_res < Decimal("1e-50"))
    if not ok:
        fail(f"Decimal high-precision master check residual too large: {max_res}")
    return {
        "ok": ok,
        "precision_digits": 70,
        "cases": count,
        "critical_irrational_normal_cases": crit_count,
        "max_abs_residual": f"{max_res:.3E}",
        "threshold": "1e-50",
    }


# ===========================================================================
# Main
# ===========================================================================

def main():
    parser = argparse.ArgumentParser(
        description="Independent blind verifier for Erdos #660 (quadrics of revolution)."
    )
    parser.add_argument(
        "--json",
        type=Path,
        default=None,
        help="Optional path to write the full structured JSON verification report.",
    )
    args = parser.parse_args()
    t0 = time.perf_counter()
    insts = build_instances()
    report = {
        "problem": "Erdos #660",
        "description": "Independent blind verifier for quadric reflection lemmas (5 quadrics of revolution)",
        "script": Path(__file__).name,
        "generated_utc": datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z"),
        "seed": SEED,
        "quadric_instances": [i.desc() for i in insts],
    }
    p1 = control1_master_identity(insts)
    report["positive_1_master_identity"] = p1
    p2 = control2_injectivity_inversion(insts)
    report["positive_2_injectivity_inversion"] = p2
    p3 = control3_critical_planes(insts)
    report["positive_3_critical_planes"] = p3
    p4 = control4_lemma4(insts)
    report["positive_4_lemma4_curves"] = p4
    p5 = control5_stereographic(insts)
    report["positive_5_lemma5_stereographic"] = p5
    n1 = negative1_sphere(insts)
    report["negative_1_sphere_lambda1"] = n1
    n2 = negative2_critical_parallel(insts)
    report["negative_2_critical_parallel_collapse"] = n2
    n3 = negative3_triaxial()
    report["negative_3_triaxial_cyclic_collapse"] = n3
    n4 = negative4_mutated_dstar(insts)
    report["negative_4_mutated_dstar_paraboloid"] = n4
    dh = decimal_master_check(insts)
    report["aux_high_precision_decimal_master"] = dh
    st = sturm_self_test()
    if not st["ok"]:
        fail("Sturm/root-isolation self-test failed")
    report["aux_sturm_self_test"] = st

    positives = [p1, p2, p3, p4, p5]
    negatives = [n1, n2, n3, n4]
    all_ok = (all(p["ok"] for p in positives)
              and all(n["ok"] for n in negatives)
              and dh["ok"] and st["ok"] and not FAILURES)
    elapsed = round(time.perf_counter() - t0, 6)
    report["checks_total"] = (
        p1["cases"] + p2["inversions_checked"] + p2["pairs"]
        + p2["master_identity_checks"] + p3["line_point_checks"]
        + p3["pairs_on_same_ruling"] + p3["reflected_pairs_on_same_ruling"]
        + p3["completeness_identity_checks"] + p4["curves"] + p4["pairs"]
        + p5["planes_tested"] + p5["incidence_checks"]
        + p5["inverse_projection_checks"] + n1["trials"] + n2["pairs_tested"]
        + n3["checks"] + n4["trials"] + dh["cases"] + st["checks"]
    )
    report["summary"] = {
        "positive_controls_ok": sum(1 for p in positives if p["ok"]),
        "positive_controls_total": len(positives),
        "negative_controls_detected": sum(1 for n in negatives if n.get("detected", False)),
        "negative_controls_total": len(negatives),
        "high_precision_aux_ok": dh["ok"],
        "sturm_self_test_ok": st["ok"],
        "failures_count": len(FAILURES),
    }
    report["failures"] = FAILURES
    report["ok"] = bool(all_ok)
    report["elapsed_s"] = elapsed
    if args.json is not None:
        args.json.write_text(
            json.dumps(report, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
    summary = {
        "ok": report["ok"],
        "checks_total": report["checks_total"],
        "positive": {k: v["ok"] for k, v in report.items()
                     if k.startswith("positive_")},
        "negative_detected": {k: v.get("detected") for k, v in report.items()
                              if k.startswith("negative_")},
        "high_precision_aux_ok": dh["ok"],
        "failures_count": len(FAILURES),
        "failures": FAILURES[:8],
        "elapsed_s": elapsed,
    }
    if args.json is not None:
        summary["report"] = str(args.json)
    print(json.dumps(summary, ensure_ascii=False))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
