#!/usr/bin/env python3
"""Independent exact rational checker for Erdős #128 algebraic identities and bounds.
Standard library only; no floating-point decisions; no external files required."""

import json
import sys
from fractions import Fraction
from itertools import product


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def make_choice(w, i, sgn):
    x = [0] * 5
    x[(i - 1) % 5] = w[(i - 1) % 5]
    x[(i + 1) % 5] = w[(i + 1) % 5]
    j = (i + 2 * sgn) % 5
    x[j] = 50 - w[(i - 1) % 5] - w[(i + 1) % 5]
    return x


def consecutive_cost(x):
    return sum(x[k] * x[(k + 1) % 5] for k in range(5))


def check_ten_halves():
    n = 100
    nt = 0
    for w in product(range(18, 23), repeat=5):
        if sum(w) != n:
            continue
        nt += 1
        costs = []
        for i in range(5):
            for sgn in (1, -1):
                x = make_choice(w, i, sgn)
                require(sum(x) == 50 and all(0 <= x[k] <= w[k] for k in range(5)), (w, i, sgn))
                costs.append(consecutive_cost(x))

        s = [Fraction(w[(k - 1) % 5] + w[(k + 1) % 5], n) for k in range(5)]
        avg = Fraction(sum(costs), len(costs) * n * n)
        rhs = Fraction(1, 50) - Fraction(1, 10) * sum(
            (si - Fraction(2, 5)) ** 2 for si in s
        )
        require(avg == rhs, (w, "average identity", avg, rhs))

        wn = [Fraction(z, n) for z in w]
        rhs_min = Fraction(1, 50) - Fraction(92, 10000) * (max(wn) - min(wn))
        require(Fraction(min(costs), n * n) <= rhs_min, (w, "linear minimum bound"))

    require(nt == 381, f"expected 381 tuples, got {nt}")

    # Negative mutation control: move partial fill from i+2 to i-2 on asymmetric tuple.
    w = (18, 20, 20, 21, 21)
    x = make_choice(w, 0, 1)
    mut = x[:]
    r = x[2]
    mut[2] -= r
    mut[3] += r
    require(sum(mut) == 50 and mut != x and mut == make_choice(w, 0, -1), "mutation mismatch")
    require(consecutive_cost(mut) != consecutive_cost(x), "mutation did not alter cost")
    return nt


def check_theorem_constants():
    # Core size bound: f(0.006) = 0.04*0.006 - 0.006^2/2 > 0.0002
    D = Fraction(6, 1000)
    M0 = Fraction(1, 5000)
    require(Fraction(4, 100) * D - D * D / 2 > M0, "core bound failed")

    # Good class min weight and triangle-free gap
    u_min = Fraction(19, 100) - D
    require(u_min == Fraction(184, 1000) and u_min > 2 * Fraction(4, 100), "good core gap failed")

    # Reassigned weights in [0.184, 0.216]
    rho_min = Fraction(68, 216)
    rho_max = Fraction(132, 184)
    saving = Fraction(2, 10) * rho_min
    cost_d2 = Fraction(2, 10) + Fraction(2, 10) * rho_max
    require(saving > Fraction(62, 1000), "saving bound failed")
    require(cost_d2 < Fraction(344, 1000), "distance-2 cost bound failed")

    # Three charging cases with 0.059 and 0.14
    c59 = Fraction(59, 1000)
    c14 = Fraction(14, 100)
    # Case 1: b = 0
    require(Fraction(6, 10) * D < c59 * Fraction(92, 1000), "case 1 cost failed")
    require(D <= c14 * Fraction(92, 1000), "case 1 ratio failed")
    # Case 2: b > 0, x <= 0.04
    b_max = Fraction(2, 100)
    require(Fraction(6, 10) * (b_max + D) < c59 * Fraction(288, 1000), "case 2 cost failed")
    require(b_max + D <= c14 * Fraction(288, 1000), "case 2 ratio failed")
    # Case 3: b > 0, x > 0.04 (q^2 <= 0.0002 < (1415/100000)^2)
    q_up = Fraction(1415, 100000)
    require(q_up * q_up > M0, "q upper bound invalid")
    require(Fraction(344, 1000) * q_up + Fraction(6, 10) * D < c59 * Fraction(144, 1000), "case 3 cost failed")
    require(q_up + D <= c14 * Fraction(144, 1000), "case 3 ratio failed")

    # Linear margin combination: 0.99*(0.02 - 0.003 M') + 0.01*(0.02 - 0.0092 R' + 0.14 M')
    coef_M = Fraction(99, 100) * Fraction(3, 1000) - Fraction(1, 100) * c14
    coef_R = Fraction(1, 100) * Fraction(92, 10000)
    require(coef_M >= Fraction(1, 1000) and coef_R >= Fraction(9, 100000), "linear margin failed")

    # Theorem 2 (deletion distance B <= 3/100000)
    B_max = Fraction(3, 100000)
    # Case 2: D > 1/300
    D_thr = Fraction(1, 300)
    require(Fraction(15, 100) * D_thr + D_thr * D_thr / 2 > B_max, "thm2 imbalance failed")
    # Case 4: w_i in [0.19, 0.21], M > 0.0002
    r_lo = Fraction(8, 21)
    r_hi = Fraction(12, 19)
    require(Fraction(2, 10) * r_lo == Fraction(8, 105), "thm2 saving exact")
    require(Fraction(4, 10) + Fraction(2, 10) * r_hi * r_hi < Fraction(48, 100), "thm2 internal cost")
    require(Fraction(2, 10) + Fraction(2, 10) * r_hi < Fraction(48, 100), "thm2 d2 cost")
    require(Fraction(8, 105) * M0 > Fraction(48, 100) * B_max, "thm2 deletion radius failed")
    return True


def main():
    nt = check_ten_halves()
    check_theorem_constants()
    print(json.dumps({
        "ok": True,
        "ten_halves_tuples": nt,
        "mutation_control_ok": True,
        "theorem_constants_exact_ok": True,
    }, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
