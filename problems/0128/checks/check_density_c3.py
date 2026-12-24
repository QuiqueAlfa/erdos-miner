#!/usr/bin/env python3
# Exact checks for problems/0128/densidad-c3.md; stdlib only, no file/network I/O.
import json, sys
from fractions import Fraction as F
from itertools import product
def mx_quad(a, b, c):
    xs = [F(0), F(1)]
    if a:
        tv = -b / (2 * a)
        if 0 <= tv <= 1: xs.append(tv)
    return max(a*x*x + b*x + c for x in xs)
def row_eval(A, M0, H0, J, C0, Bcap):
    base = A*H0/2 - H0*H0/4; a = H0*H0/4; D = C0*J*M0
    qm = mx_quad(a - D, -2*a + F(3, 4)*D, a + D/4)
    hsum = H0 + J*J/(4*H0)
    c1 = F("1.342")/(F("1.5")*A - H0); c2 = F("1.155")/(A - H0)
    c3 = 1/(A - hsum); c4 = 4*J/(A*A); creq = max(c1, c2, c3, c4)
    flags = {"h0_margin_gt_M0": base > M0, "J2_ge_M0": J*J >= M0,
             "term4_monotone": 2*H0 < A/2, "fourM0_div_A_lt_A": 4*M0/A < A,
             "J_lt_half_A": J < A/2, "H0_lt_half_A": H0 < A/2,
             "A_gt_hsum": A > hsum, "C0_covers_terms": creq <= C0,
             "quad_lt_Bcap": qm < Bcap}
    return {"flags": flags, "h_margin": base - M0, "j_margin": J*J - M0,
            "c_req": creq, "c_margin": C0 - creq, "quad_max": qm,
            "quad_margin": Bcap - qm}

def row_ok(r): return all(r["flags"].values())
R = lambda x: round(float(x), 10)
q = F("2") - F("1.991"); e0 = F("0.1985")
D1 = F("0.0023")/F("0.15"); D2 = F("0.0008")/F("0.15")
lo1 = (F("0.1") - D1)/(F("0.2") + 3*D1)
hi1 = min(F(1), (F("0.1") + 4*D1)/(F("0.2") - 2*D1))
lo2 = (F("0.1") - D2)/(F("0.2") + 3*D2)
hi2 = min(F(1), (F("0.1") + 4*D2)/(F("0.2") - 2*D2))
Bcom = q/4 + q*q/4
K1 = (2 + F(1))/F("0.34"); K2 = (2 + F("0.642")**2)/F("0.438")
B9 = (F(9) + F(1, 2))*q*q; B61 = F("6.1")*q*q
crit1 = {
    "q_eq_0009": q == F("0.009"), "common_B_le_0023": Bcom <= F("0.0023"),
    "D1_lt_point1": D1 < F("0.1"), "props1_in_34_1": lo1 >= F("0.34") and hi1 <= 1,
    "K1_le_9": K1 <= 9, "B9_le_0008": B9 <= F("0.0008"),
    "D2_lt_point1": D2 < F("0.1"), "props2_in_438_642": lo2 >= F("0.438") and hi2 <= F("0.642"),
    "K2_le_5_6": K2 <= F("5.6"), "B61_lt_0005": B61 < F("0.0005"),
}
def crit2_for(e):
    integ = F("0.4") - 2*e; u = integ/F("0.025")
    flags = {"deficit_integral_le_003": integ <= F("0.003"), "u_le_12": u <= F("0.12"),
             "part_ge_44_gt_04": (1 - u)/2 >= F("0.44"),
             "min_deg_gap_pos": F("0.375") - u > 2*(1 - u)/7,
             "Mprime_lt_0023": F("0.2") + F("1.25")*F("0.01")**2 - e + F("0.00065") < F("0.0023")}
    return flags, integ, u
f2, integ, umax = crit2_for(e0); qs = F("0.0164"); ql = F("0.125")
fqs = qs*(F("0.2") - qs); fql = ql*(F("0.2") - ql)
cM = (F("0.2") - e0) + F("1.5")*qs*qs
disc = qs*qs + 4*cM; yhi = (qs + F("0.0888"))/2; Mhi = yhi*yhi
crit2 = dict(f2)
crit2.update({
    "q_interval": qs <= ql, "q_concave_at_0164": fqs > F("0.003"),
    "q_concave_at_125": fql > F("0.003"),
    "clone_shift_eq_02": 1 - 2*F("0.4") == F("0.2"), "clone_gt_18": F("0.2") - qs > F("0.18"),
    "mantel_coeff": F(25, 4) - 5 == F("1.25"), "M_c_eq_00190344": cM == F("0.00190344"),
    "M_sqrt_lt_0888": disc < F("0.0888")**2, "M_lt_0028": Mhi < F("0.0028"),
})
r1p = (F("0.18"), F("0.0028"), F("0.035"), F("0.053"), F("8.1"), F("0.00065"))
r2p = (F("0.19"), F("0.0023"), F("0.027"), F("0.048"), F("7.2"), F("0.0005"))
r1 = row_eval(*r1p); r2 = row_eval(*r2p)
wpl = F("0.2") - 2*F("0.00065")/F("0.15")
Mph = F("0.2") + F("1.25")*F("0.01")**2 - e0 + F("0.00065")
apply = {"e_ge_1985": e0 >= F("0.1985"), "row1_w_gt_18": F("0.2") - qs > F("0.18"),
         "row1_M_lt_0028": Mhi < F("0.0028"), "wprime_gt_19": wpl > F("0.19"),
         "Mprime_lt_0023": Mph < F("0.0023")}
W0 = (20, 20, 20, 20, 20)
def masses(w, i, d, fill=50):
    im = (i - 1) % 5; ip = (i + 1) % 5; pc = (i + 2*d) % 5
    p = fill - w[im] - w[ip]; m = [0, 0, 0, 0, 0]
    m[im] = w[im]; m[ip] = w[ip]; m[pc] = p
    return m, p, im, ip, pc
def grid_eval(fill):
    pts = bad = fbad = 0
    for w in product(range(18, 23), repeat=5):
        if sum(w) != 100: continue
        pts += 1; tot = 0
        for i in range(5):
            for d in (1, -1):
                m, p, im, ip, pc = masses(w, i, d, fill)
                if p < 0 or p > w[pc]: fbad += 1
                tot += sum(m[j]*m[(j + 1) % 5] for j in range(5))
        rhs = 2000 - sum((w[(i - 1) % 5] + w[(i + 1) % 5] - 40)**2 for i in range(5))
        if tot != rhs: bad += 1
    return pts, bad, fbad
def pair_counts(chs):
    edge = [[0]*5 for _ in range(5)]; expc = [[0]*5 for _ in range(5)]; lin = [0]*5
    for i, d in chs:
        m, p, im, ip, pc = masses(W0, i, d)
        for j in range(5):
            k = (j + 1) % 5
            if m[j] and m[k]: edge[j][k] += 1; edge[k][j] += 1
        k = (i + d) % 5; lin[k] += 1
        for a in (im, ip):
            u, v = (a, k) if a <= k else (k, a)
            expc[u][v] += 1
            if u != v: expc[v][u] += 1
    return edge, expc, lin
def pair_products(chs):
    keys = [(a, b) for a in range(5) for b in range(a, 5)]
    cnt = {f"{a},{b}": [0, 0, 0] for a, b in keys}
    for i, d in chs:
        m, _, _, _, _ = masses(W0, i, d)
        pr = [F(x, 20) for x in m]
        for a, b in keys:
            v = pr[a]*pr[b]
            if v == 1: cnt[f"{a},{b}"][0] += 1
            elif v == F(1, 2): cnt[f"{a},{b}"][1] += 1
            elif v == F(1, 4): cnt[f"{a},{b}"][2] += 1
    return {k: tuple(v) for k, v in cnt.items()}
choices = [(i, d) for i in range(5) for d in (1, -1)]
edge, expc, lin = pair_counts(choices); edge9, _, _ = pair_counts(choices[:-1])
prod = pair_products(choices); prod9 = pair_products(choices[:-1])
edge_exp = [[2 if (a - b) % 5 in (1, 4) else 0 for b in range(5)] for a in range(5)]
exp_exp = [[2 if (a == b or (a - b) % 5 in (2, 3)) else 0 for b in range(5)] for a in range(5)]
prod_exp = {f"{a},{b}": ((4, 0, 2) if a == b else (0, 2, 0) if b - a in (1, 4) else (2, 2, 0))
            for a in range(5) for b in range(a, 5)}
gp, gbad, gfbad = grid_eval(50); mp, mbad, mfbad = grid_eval(51)
grid_ok = gp == 381 and gbad == 0 and gfbad == 0
counts_ok = len(choices) == 10 and edge == edge_exp and expc == exp_exp and lin == [2]*5
prod_ok = len(prod_exp) == 15 and prod == prod_exp
fm, im, um = crit2_for(F("0.197"))
m1 = row_eval(r1p[0], F("0.0030"), r1p[2], r1p[3], r1p[4], r1p[5])
m2 = row_eval(r2p[0], F("0.0025"), r2p[2], r2p[3], r2p[4], r2p[5])
mcap = row_eval(r1p[0], r1p[1], r1p[2], r1p[3], r1p[4], F("0.00062"))
mc0 = row_eval(r1p[0], r1p[1], r1p[2], r1p[3], F("8.0"), r1p[5])
neg_ok = (not all(fm.values())) and (not row_ok(m1)) and (not row_ok(m2)) and mbad > 0
mut_ok = (not row_ok(mcap)) and (not row_ok(mc0)) and (edge9 != edge_exp) and (prod9 != prod_exp)
ok = (all(crit1.values()) and all(crit2.values()) and row_ok(r1) and row_ok(r2)
      and all(apply.values()) and grid_ok and counts_ok and prod_ok and neg_ok and mut_ok)
rows_out = [{"flags": r["flags"], "h_margin": R(r["h_margin"]), "j_margin": R(r["j_margin"]), "c_req": R(r["c_req"]), "c_margin": R(r["c_margin"]), "quad_max": R(r["quad_max"]), "quad_margin": R(r["quad_margin"])} for r in (r1, r2)]
out = {
    "ok": ok, "crit1": crit1, "crit2": crit2, "rows": rows_out, "apply": apply,
    "direct": {"grid_points": gp, "grid_ok": grid_ok, "grid_bad": gbad, "grid_fill_bad": gfbad,
               "edge_counts": edge, "edge_expected": edge_exp, "edge_ok": edge == edge_exp,
               "expanded_counts": expc, "expanded_expected": exp_exp, "expanded_ok": expc == exp_exp,
               "linear_counts": lin, "linear_ok": lin == [2]*5,
               "pair_products": prod, "pair_products_expected": prod_exp, "pair_products_ok": prod_ok},
    "margins": {"crit1_common_B": R(F("0.0023") - Bcom), "crit1_B9": R(F("0.0008") - B9),
                "crit1_B61": R(F("0.0005") - B61), "crit2_f0164": R(fqs - F("0.003")),
                "crit2_M": R(F("0.0028") - Mhi),
                "crit2_mindeg": R(F("0.375") - umax - 2*(1 - umax)/7),
                "apply_w": R(wpl - F("0.19")), "apply_M": R(F("0.0023") - Mph)},
    "negative": {
        "e_197": {"detected": not all(fm.values()), "flags": fm},
        "row1_M0_0030": {"detected": not row_ok(m1), "flags": m1["flags"]},
        "row2_M0_0025": {"detected": not row_ok(m2), "flags": m2["flags"]},
        "grid_fill_51": {"detected": mbad > 0, "bad_points": mbad}},
    "mutation": {
        "row1_Bcap_00062": {"detected": not row_ok(mcap), "flags": mcap["flags"]},
        "row1_C0_8_0": {"detected": not row_ok(mc0), "flags": mc0["flags"]},
        "counts_drop_one": {"detected": edge9 != edge_exp},
        "products_drop_one": {"detected": prod9 != prod_exp}},
}
print(json.dumps(out, sort_keys=True, separators=(",", ":")))
sys.exit(0 if ok else 1)
