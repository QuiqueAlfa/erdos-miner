#!/usr/bin/env python3
"""Independent exact-arithmetic verifier for the Erdős #39 sparse parabola barrier.

Standard library only; no network, no subprocesses, no file writes, no floats.
Prints a structured JSON verification report to stdout and exits 0 iff all checks pass.
"""
from __future__ import annotations

import json
import random
import sys
from fractions import Fraction as F
from math import comb, isqrt


# ---------------------------------------------------------------------------
# Exact rational Fourier-Motzkin elimination
# ---------------------------------------------------------------------------

def jf(x) -> str:
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def fm_feasible(nvar: int, constraints) -> bool:
    """Return True iff the rational system c . x <= rhs (< if strict) is feasible."""
    cons = []
    for coeffs, rhs, strict in constraints:
        c = tuple(F(x) for x in coeffs)
        r = F(rhs)
        if len(c) != nvar:
            raise ValueError("constraint dimension mismatch")
        if all(x == 0 for x in c):
            ok = (r > 0) if strict else (r >= 0)
            if not ok:
                return False
            continue
        cons.append((c, r, bool(strict)))
    if nvar == 0:
        return True
    idx = nvar - 1
    upper, lower, zero = [], [], []
    for c, r, s in cons:
        a = c[idx]
        rest = c[:idx]
        if a > 0:
            upper.append((a, rest, r, s))
        elif a < 0:
            lower.append((a, rest, r, s))
        else:
            zero.append((rest, r, s))
    new = list(zero)
    for a, cu, ru, su in upper:
        for b, cl, rl, sl in lower:
            mu = -b  # > 0
            ml = a   # > 0
            cc = tuple(mu * cu[i] + ml * cl[i] for i in range(idx))
            rr = mu * ru + ml * rl
            new.append((cc, rr, su or sl))
    ded, seen = [], set()
    for item in new:
        if item not in seen:
            seen.add(item)
            ded.append(item)
    return fm_feasible(idx, ded)


def fm_implies(premises, conclusion, nvar: int = 3) -> bool:
    """Return True iff conjunction of premises implies conclusion."""
    c, r, s = conclusion
    neg = (tuple(-F(x) for x in c), -F(r), not s)
    return not fm_feasible(nvar, list(premises) + [neg])


# ---------------------------------------------------------------------------
# Exact linear expressions in (v, d, b)
# ---------------------------------------------------------------------------

def E(v=0, d=0, b=0, c=0):
    return ((F(v), F(d), F(b)), F(c))


def eadd(x, y):
    return (tuple(x[0][i] + y[0][i] for i in range(3)), x[1] + y[1])


def esub(x, y):
    return (tuple(x[0][i] - y[0][i] for i in range(3)), x[1] - y[1])


def escale(k, x):
    k = F(k)
    return (tuple(k * z for z in x[0]), k * x[1])


def ezero(x) -> bool:
    return all(z == 0 for z in x[0]) and x[1] == 0


# ---------------------------------------------------------------------------
# 1. Theorem 1 symbolic & Fourier-Motzkin checks
# ---------------------------------------------------------------------------

def check_theorem1_linear():
    v, d, b = E(1, 0, 0), E(0, 1, 0), E(0, 0, 1)
    w = esub(d, v)
    r = eadd(eadd(v, b), E(c=-2))
    L = eadd(esub(w, v), escale(4, r))
    M = eadd(esub(w, v), escale(2, r))

    identities = {
        "L_eq_d_plus_2v_plus_4b_minus_8": ezero(esub(L, E(2, 1, 4, -8))),
        "M_eq_d_plus_2b_minus_4": ezero(esub(M, E(0, 1, 2, -4))),
        "v_plus_L_plus_M_minus_2b": ezero(esub(esub(eadd(eadd(v, L), M), escale(2, b)), E(3, 2, 4, -12))),
        "w_plus_4r_minus_2": ezero(esub(esub(eadd(w, escale(4, r)), E(c=2)), E(3, 1, 4, -10))),
        "scale_alignment_2I_minus_k": ezero(
            esub(esub(eadd(w, escale(4, r)), escale(2, eadd(b, E(c=F(-1, 7))))), E(3, 1, 2, F(-54, 7)))
        ),
    }

    # Normalized base inequalities (divided by a > 0, dropping o(1)):
    # v >= 1, d >= 2, b >= 1, b <= v, v <= d, 7v + 2d < 12.
    base = [
        ((-F(1), F(0), F(0)), F(-1), False),
        ((F(0), -F(1), F(0)), F(-2), False),
        ((F(0), F(0), -F(1)), F(-1), False),
        ((-F(1), F(0), F(1)), F(0), False),
        ((F(1), -F(1), F(0)), F(0), False),
        ((F(7), F(2), F(0)), F(12), True),
    ]
    conds = [
        ("v+L+M<2b", ((F(3), F(2), F(4)), F(12), True)),
        ("w+4r<2", ((F(3), F(1), F(4)), F(10), True)),
        ("v<8/7", ((F(1), F(0), F(0)), F(8, 7), True)),
        ("scale_alignment", ((F(3), F(1), F(2)), F(54, 7), True)),
    ]
    base_feasible = fm_feasible(3, base)
    derived = {name: fm_implies(base, cc, 3) for name, cc in conds}

    pt = (F(1), F(2), F(1))
    def sat(coeffs, rhs, strict):
        lhs = sum(F(coeffs[i]) * pt[i] for i in range(3))
        return lhs < F(rhs) if strict else lhs <= F(rhs)
    witness_ok = all(sat(*z) for z in base) and all(sat(*z[1]) for z in conds)

    return {
        "identities": identities,
        "base_feasible": base_feasible,
        "derived_from_base": derived,
        "positive_witness_1_2_1_ok": witness_ok,
        "ok": all(identities.values()) and base_feasible and all(derived.values()) and witness_ok,
    }


# ---------------------------------------------------------------------------
# 2. Cost A (5-variable Fourier-Motzkin) and Cost B (exact primes & polynomials)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for q in range(3, isqrt(n) + 1, 2):
        if n % q == 0:
            return False
    return True


def pmul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def psub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else F(0)) - (b[i] if i < len(b) else F(0)) for i in range(n)]


def ppow(a, k: int):
    out = [F(1)]
    for _ in range(k):
        out = pmul(out, a)
    return out


def check_cost_A():
    # Variables (v, d, C, a, e) where C = v + u, u >= a - e, d <= C:
    # v - C + a - e <= 0   and   d - C <= 0.
    premises = [
        ((1, 0, -1, 1, -1), 0, False),
        ((0, 1, -1, 0, 0), 0, False),
    ]
    bound_ok = fm_implies(premises, ((7, 2, -9, 7, -7), 0, False), 5)
    strict_ok = fm_implies(premises + [((0, 0, 9, -19, 7), 0, True)], ((7, 2, 0, -12, 0), 0, True), 5)
    mutant_rejected = not fm_implies(premises, ((7, 2, -9, 7, -6), 0, False), 5)
    return {
        "bound_7v_2d_le_9C_minus_7a_plus_7e": bound_ok,
        "strict_9C_plus_7e_lt_19a_implies_7v_2d_lt_12a": strict_ok,
        "mutant_7e_to_6e_rejected": mutant_rejected,
        "ok": bound_ok and strict_ok and mutant_rejected,
    }


def check_cost_B():
    small_primes = [p for p in range(3, 256, 2) if is_prime(p)]
    small_ok = all(pow(2 * p - 1, 18) > pow(p, 19) for p in small_primes)

    # Exact polynomial identity for (2p - 1)^4 - 8p^4 and positivity for p >= 256
    diff_poly = psub(ppow([F(-1), F(2)], 4), [F(0), F(0), F(0), F(0), F(8)])
    poly_ok = diff_poly == [F(1), F(-8), F(24), F(-32), F(8)]
    shifted_coeffs = [comb(4, i) * (2**i * 511**(4 - i) - 8 * 256**(4 - i)) for i in range(5)]
    shifted_positive = min(shifted_coeffs) > 0

    # Exact rational identity in l = log_p(2):
    # (19 - 12l)(9 + 27l/4) - 19(9 - 2l) = l * (233/4 - 81l)
    lhs = pmul([F(19), F(-12)], [F(9), F(27, 4)])
    rhs = [F(171), F(-38)]
    ident_ok = psub(lhs, rhs) == pmul([F(0), F(1)], [F(233, 4), F(-81)])
    margin_at_1_8 = F(233, 4) - F(81, 8)
    margin_ok = (margin_at_1_8 == F(385, 8)) and (margin_at_1_8 > 0)

    return {
        "odd_primes_lt_256_checked": len(small_primes),
        "all_small_primes_t_gt_19_18": small_ok,
        "poly_identity_2p_minus_1_pow4_minus_8p4_ok": poly_ok,
        "shifted_coeffs_at_p_minus_256": shifted_coeffs,
        "shifted_all_positive_for_p_ge_256": shifted_positive,
        "rational_identity_in_l_ok": ident_ok,
        "margin_at_l_eq_1_8": jf(margin_at_1_8),
        "ok": small_ok and poly_ok and shifted_positive and ident_ok and margin_ok,
    }


# ---------------------------------------------------------------------------
# 3. Small finite fields F_{p^n} (n = 1, 2) and exact linear algebra
# ---------------------------------------------------------------------------

class FiniteField:
    def __init__(self, p: int, n: int = 1):
        if p % 2 == 0 or n not in (1, 2):
            raise ValueError("only odd prime p and n in {1, 2}")
        self.p, self.n = p, n
        if n == 1:
            self.nonres = None
            self.elems = [(a,) for a in range(p)]
        else:
            self.nonres = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)
            self.elems = [(a, b) for a in range(p) for b in range(p)]
        self.zero = (0,) * n

    def add(self, x, y):
        p = self.p
        return tuple((x[i] + y[i]) % p for i in range(self.n))

    def mul(self, x, y):
        p = self.p
        if self.n == 1:
            return ((x[0] * y[0]) % p,)
        a, b = x
        c, d = y
        return ((a * c + self.nonres * b * d) % p, (a * d + b * c) % p)

    @property
    def name(self) -> str:
        return f"F_{self.p}" if self.n == 1 else f"F_{self.p**self.n}"


def rref_basis(rows, p: int):
    m = [[v % p for v in r] for r in rows if any(v % p for v in r)]
    if not m:
        return []
    nr, nc = len(m), len(m[0])
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if m[i][c]), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = pow(m[r][c], -1, p)
        m[r] = [(v * inv) % p for v in m[r]]
        for i in range(nr):
            if i != r and m[i][c]:
                f = m[i][c]
                m[i] = [(m[i][j] - f * m[r][j]) % p for j in range(nc)]
        r += 1
        if r == nr:
            break
    return [tuple(m[i]) for i in range(r)]


def nullspace_mod(A, p: int, ncols: int):
    m = [[v % p for v in row] for row in A]
    if not m:
        return [tuple(1 if i == j else 0 for i in range(ncols)) for j in range(ncols)]
    pivots = []
    r, nrows = 0, len(m)
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if m[i][c]), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = pow(m[r][c], -1, p)
        m[r] = [(v * inv) % p for v in m[r]]
        for i in range(nrows):
            if i != r and m[i][c]:
                f = m[i][c]
                m[i] = [(m[i][j] - f * m[r][j]) % p for j in range(ncols)]
        pivots.append(c)
        r += 1
        if r == nrows:
            break
    free = [c for c in range(ncols) if c not in pivots]
    out = []
    for f in free:
        x = [0] * ncols
        x[f] = 1
        for i, pc in enumerate(pivots):
            x[pc] = (-m[i][f]) % p
        out.append(tuple(x))
    return out


def affdim(points, p: int) -> int:
    if len(points) <= 1:
        return 0
    base = points[0]
    diffs = [tuple((pt[j] - base[j]) % p for j in range(len(base))) for pt in points[1:]]
    return len(rref_basis(diffs, p))


def vertical_kernel(U_basis, p: int, n: int):
    if not U_basis:
        return []
    d = len(U_basis)
    BT = [[U_basis[i][j] for i in range(d)] for j in range(n)]
    coeffs = nullspace_mod(BT, p, d)
    ys = []
    for c in coeffs:
        y = [0] * n
        for i, ci in enumerate(c):
            if ci:
                for j in range(n):
                    y[j] = (y[j] + ci * U_basis[i][n + j]) % p
        ys.append(tuple(y))
    return rref_basis(ys, p)


def analyze_subset(field: FiniteField, X):
    p, n = field.p, field.n
    v = affdim(X, p)
    graph = [tuple(x) + tuple(field.mul(x, x)) for x in X]
    d = affdim(graph, p)
    w = d - v
    if len(X) <= 1:
        Vb, Ub = [], []
    else:
        x0, g0 = X[0], graph[0]
        Vb = rref_basis([tuple((x[j] - x0[j]) % p for j in range(n)) for x in X[1:]], p)
        Ub = rref_basis([tuple((g[j] - g0[j]) % p for j in range(2 * n)) for g in graph[1:]], p)
    Wb = vertical_kernel(Ub, p, n)
    assert len(Vb) == v and len(Ub) == d and len(Wb) == w
    return {"v": v, "d": d, "w": w, "V": Vb, "U": Ub, "W": Wb}


def ceil_log_p(r: int, p: int) -> int:
    k, acc = 0, 1
    while acc < r:
        acc *= p
        k += 1
    return k


def test_subset(field: FiniteField, X, acc):
    p = field.p
    inf = analyze_subset(field, X)
    v, w = inf["v"], inf["w"]
    acc["subsets"] += 1
    if len(X) > (2 ** v) * (p ** w):
        acc["fiber_failures"] += 1
    Xset = set(X)
    for h in field.elems:
        if h == field.zero:
            continue
        Y = [y for y in X if field.add(y, h) in Xset]
        mh = len(Y)
        if mh == 0:
            continue
        s = affdim(Y, p)
        hV = rref_basis([field.mul(h, vb) for vb in inf["V"]], p)
        union = rref_basis(hV + inf["W"], p)
        inter = v + w - len(union)
        t = v - inter
        cl = ceil_log_p(mh, p)
        acc["pairs"] += 1
        ok = (
            s <= inter
            and mh <= p ** inter
            and t >= 0
            and (p ** t) * mh <= p ** v
            and t <= v - cl
            and (mh == 1 or t <= v - 1)
        )
        if not ok:
            acc["rank_failures"] += 1
    return inf


def check_finite_fields():
    exhaustive = []
    for p, n in [(3, 1), (5, 1), (7, 1), (11, 1), (3, 2)]:
        field = FiniteField(p, n)
        q = len(field.elems)
        acc = {"subsets": 0, "pairs": 0, "fiber_failures": 0, "rank_failures": 0}
        for mask in range(1, 1 << q):
            X = [field.elems[i] for i in range(q) if (mask >> i) & 1]
            test_subset(field, X, acc)
        exhaustive.append({
            "field": field.name,
            "subsets_checked": acc["subsets"],
            "pairs_checked": acc["pairs"],
            "ok": acc["fiber_failures"] == 0 and acc["rank_failures"] == 0,
        })

    # Labeled deterministic sample on F_25 (not exhaustive)
    f25 = FiniteField(5, 2)
    rng = random.Random(39)
    acc25 = {"subsets": 0, "pairs": 0, "fiber_failures": 0, "rank_failures": 0}
    for _ in range(256):
        X = rng.sample(f25.elems, rng.randint(1, len(f25.elems)))
        test_subset(f25, X, acc25)
    sample = {
        "field": f25.name,
        "seed": 39,
        "subsets_sampled": acc25["subsets"],
        "pairs_checked": acc25["pairs"],
        "ok": acc25["fiber_failures"] == 0 and acc25["rank_failures"] == 0,
    }
    return {
        "exhaustive": exhaustive,
        "total_exhaustive_subsets": sum(x["subsets_checked"] for x in exhaustive),
        "total_exhaustive_pairs": sum(x["pairs_checked"] for x in exhaustive),
        "sample_F25": sample,
        "ok": all(x["ok"] for x in exhaustive) and sample["ok"],
    }


# ---------------------------------------------------------------------------
# 4. Adversarial mutation controls
# ---------------------------------------------------------------------------

def check_mutations():
    base = [
        ((-F(1), F(0), F(0)), F(-1), False),
        ((F(0), -F(1), F(0)), F(-2), False),
        ((F(0), F(0), -F(1)), F(-1), False),
        ((-F(1), F(0), F(1)), F(0), False),
        ((F(1), -F(1), F(0)), F(0), False),
        ((F(7), F(2), F(0)), F(12), True),
    ]
    # N1: mutating 4b -> 5b in v + L + M < 2b fails
    n1 = not fm_implies(base, ((F(3), F(2), F(5)), F(12), True), 3)
    # N2: mutating 9d < 19 -> 9d < 20 in (v <= d - 1 and 9d < 19) => 7v + 2d < 12 fails
    n2 = not fm_implies(
        [((F(1), -F(1), F(0)), F(-1), False), ((F(0), F(9), F(0)), F(20), True)],
        ((F(7), F(2), F(0)), F(12), True),
        3,
    )
    # N3: mutating |X| <= 2^v p^w to |X| <= p^w fails on X = {0, 1} in F_3
    f3 = FiniteField(3, 1)
    X3 = [(0,), (1,)]
    inf3 = analyze_subset(f3, X3)
    n3 = not (len(X3) <= 3 ** inf3["w"])
    # N4: mutating p^t * m_h <= p^v to p^(v-1) fails on X = {0, 1}, h = 1 in F_3
    hV = rref_basis([f3.mul((1,), vb) for vb in inf3["V"]], 3)
    inter = inf3["v"] + inf3["w"] - len(rref_basis(hV + inf3["W"], 3))
    t3 = inf3["v"] - inter
    n4 = not ((3 ** t3) * 1 <= 3 ** (inf3["v"] - 1))
    # N5: mutating t >= 1 + 3l/4 to t >= 1 + l fails at p = 257
    n5 = not ((2 * 257 - 1) ** 4 >= 16 * (257 ** 4))
    # N6: mutating t > 19/18 to t > 6/5 fails at p = 251
    n6 = not (pow(2 * 251 - 1, 5) > pow(251, 6))
    # N7: mutating M = w - v + 2r to w - v + 3r changes symbolic identity
    v, d, b = E(1, 0, 0), E(0, 1, 0), E(0, 0, 1)
    w = esub(d, v)
    r = eadd(eadd(v, b), E(c=-2))
    n7 = not ezero(esub(eadd(esub(w, v), escale(3, r)), eadd(esub(w, v), escale(2, r))))
    # N8: single-scale subfield achieves 7v + 2d = 11a < 12a (confirming multi-scale is necessary)
    f5 = FiniteField(5, 1)
    inf5 = analyze_subset(f5, f5.elems)
    n8 = (inf5["v"] == 1 and inf5["d"] == 2 and 7 * inf5["v"] + 2 * inf5["d"] == 11)

    results = {
        "N1_mutate_4b_to_5b_rejected": n1,
        "N2_mutate_19_to_20_rejected": n2,
        "N3_drop_2powv_factor_rejected": n3,
        "N4_tighten_rank_bound_rejected": n4,
        "N5_mutate_3l_4_to_l_rejected": n5,
        "N6_mutate_19_18_to_6_5_rejected": n6,
        "N7_mutate_M_2r_to_3r_rejected": n7,
        "N8_single_scale_F5_achieves_11a": n8,
    }
    return {"controls": results, "ok": all(results.values())}


def main() -> int:
    t1 = check_theorem1_linear()
    ca = check_cost_A()
    cb = check_cost_B()
    ff = check_finite_fields()
    mut = check_mutations()

    all_ok = t1["ok"] and ca["ok"] and cb["ok"] and ff["ok"] and mut["ok"]
    report = {
        "problem": "Erdos #39",
        "result": "Sparse parabolic prefix barrier: limsup (7v+2d)/a >= 12 and 9/19 exponent ceiling",
        "theorem1_linear": t1,
        "cost_A": ca,
        "cost_B": cb,
        "finite_fields": ff,
        "mutations": mut,
        "all_ok": all_ok,
    }
    print(json.dumps(report, indent=2))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
