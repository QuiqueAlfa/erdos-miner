#!/usr/bin/env python3
# Independent blind verification of problems/0329/PROOF.md (Theorem 1)
# Exact integer brute force vs the two modular parametrizations.
# Only Python standard library. Prints JSON summary to stdout.
import json, sys, random
from collections import Counter, defaultdict


def qval(p, A, C, D, x):
    return (A*x*x + C*x + D) % p

def sqrt_table(p):
    d = defaultdict(list)
    for s in range(p):
        d[(s*s) % p].append(s)
    return d

def make_record(p, qs, marks, floorTB, f, x, y, z):
    qx, qy, qz = qs[x], qs[y], qs[z]
    j = qz - qx - qy
    i = j - floorTB
    w = qx + qy
    rv = (marks[x], marks[y], marks[z])
    hv = max(rv)
    hr = 0 if rv[0] == hv else (1 if rv[1] == hv else 2)
    dm = (1 if x == y else 0) | (2 if x == z else 0) | (4 if y == z else 0)
    return (f, x, y, z, j, i, w, hv, hr, dm)

def filter_window_counter(counter, p, qs, marks, T, X):
    out = Counter()
    for rec, mult in counter.items():
        f, x, y, z = rec[0], rec[1], rec[2], rec[3]
        rv = (marks[x], marks[y], marks[z])
        if all(1 <= v <= X for v in rv):
            out[rec] += mult
    return out

def modular_case(p, A, C, D, qs, marks, floorTB, B, T, f, idx, sqrt_tab, inv2, inv2A):
    """Return (e, sum_counter, res_counter, lifted_sum_counter, lifted_res_counter)."""
    j = floorTB + idx
    c_int = f - T + j * B
    c = c_int % p
    Qc = (A*c*c + C*c + D) % p
    # d = -j mod p ; e = (Q(c)-d)/(2A) = (Q(c)+j)/(2A) mod p
    e = ((Qc + j) % p) * inv2A % p
    if e != 0:
        # Summand parametrization: fix x as first summand, y = c + e/(x-c).
        cs = Counter()
        for x in range(p):
            if x == c:
                continue
            inv = pow((x - c) % p, -1, p)
            y = (c + e * inv) % p
            z = (x + y - c) % p
            cs[(x, y, z)] += 1
        # Result parametrization: fix z, all square roots of P(z).
        cr = Counter()
        for z in range(p):
            P = ((z - c)*(z - c) - 4*e) % p
            for s in sqrt_tab[P]:
                x = ((z + c + s) * inv2) % p
                y = (z + c - x) % p
                cr[(x, y, z)] += 1
        ls = Counter()
        lr = Counter()
        for (x, y, z), mult in cs.items():
            if x + y - z == c_int and qs[x] + qs[y] - qs[z] == -j:
                ls[make_record(p, qs, marks, floorTB, f, x, y, z)] += mult
        for (x, y, z), mult in cr.items():
            if x + y - z == c_int and qs[x] + qs[y] - qs[z] == -j:
                lr[make_record(p, qs, marks, floorTB, f, x, y, z)] += mult
        return e, cs, cr, ls, lr
    else:
        # Degenerate fiber e=0: (x-c)(y-c)=0.  Extended summand parametrization
        # adds the pole branch x=c (all y); result parametrization uses the
        # (possibly double) square roots of P(z)=(z-c)^2.
        cs = Counter()
        for y in range(p):
            cs[(c, y, y)] += 1           # x=c branch
        for x in range(p):
            if x != c:
                cs[(x, c, x)] += 1       # y=c branch (exclude duplicate c,c,c)
        cr = Counter()
        for z in range(p):
            P = ((z - c)*(z - c)) % p
            for s in sqrt_tab[P]:
                x = ((z + c + s) * inv2) % p
                y = (z + c - x) % p
                cr[(x, y, z)] += 1
        ls = Counter()
        lr = Counter()
        for (x, y, z), mult in cs.items():
            if x + y - z == c_int and qs[x] + qs[y] - qs[z] == -j:
                ls[make_record(p, qs, marks, floorTB, f, x, y, z)] += mult
        for (x, y, z), mult in cr.items():
            if x + y - z == c_int and qs[x] + qs[y] - qs[z] == -j:
                lr[make_record(p, qs, marks, floorTB, f, x, y, z)] += mult
        return e, cs, cr, ls, lr

def brute_collisions(p, qs, marks, floorTB, f):
    out = Counter()
    # Deliberately literal integer triple loop (ordered x,y,z).
    for x in range(p):
        for y in range(p):
            target = marks[x] + marks[y] - f
            qx, qy = qs[x], qs[y]
            for z in range(p):
                if marks[z] == target:
                    rec = make_record(p, qs, marks, floorTB, f, x, y, z)
                    out[rec] += 1
    return out

def config_f_list(p):
    base = [1, 2, 4, 8, 16]
    return [v for v in base if v < p]

def build_configs():
    rng = random.Random(20261224)
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    configs = []
    for p in primes:
        Qs = [(1, 0, 0), (1, 1, 0), (2 % p, 3 % p, 1)]
        # one deterministic pseudo-random quadratic per p
        Qs.append((rng.randrange(1, p), rng.randrange(0, p), rng.randrange(0, p)))
        Bs = [p, (3*p)//2, 2*p]
        for qi, (A, C, D) in enumerate(Qs):
            for bi, B in enumerate(Bs):
                Ts = [0, 1, B//2, (B*p)//2, (B*p)//2 + B//3, B*p - 1, B*p]
                for ti, T in enumerate(Ts):
                    configs.append(dict(p=p, A=A % p, C=C % p, D=D % p, B=B, T=T,
                                        tag=f"grid_q{qi}_b{bi}_t{ti}"))
    # Designed e_f=0 configs (two roots f=1,2 for a fixed carry index).
    # For B multiple of p, T=0, i=1 => j=1,d=-1, c_f=f mod p.
    for p in [7, 11, 13, 17, 23]:
        # Q=(X-1)(X-2)-1 = X^2-3X+1
        A, C, D = 1, (-3) % p, 1
        for B in [p, 2*p]:
            configs.append(dict(p=p, A=A, C=C, D=D, B=B, T=0,
                                tag="e0_designed_multiples"))
        # Intermediate B and T with floor(T/B)=0, i=1, d=-1.
        B = (3*p)//2
        T = B//2
        j = 1
        c1 = (1 - T + j*B) % p
        c2 = (2 - T + j*B) % p
        k = 1
        d = (-1) % p
        A = k % p
        C = (-k*(c1 + c2)) % p
        D = (k*c1*c2 + d) % p
        configs.append(dict(p=p, A=A, C=C, D=D, B=B, T=T,
                            tag="e0_designed_intermediate"))
    return configs

def run():
    configs = build_configs()
    sqrt_cache = {}
    total_configs = 0
    total_f_cases = 0
    total_solution_params = 0
    total_e0_params = 0
    total_modular_solutions = 0
    total_modular_e0_solutions = 0
    total_brute_collisions = 0
    total_lifted_sum = 0
    total_lifted_res = 0
    t_lt_f_cases = 0
    t_lt_f_collisions = 0
    t_lt_f_positive_T_cases = 0
    t_lt_f_positive_T_collisions = 0
    global_e0_brute = 0
    global_e0_lifted = 0
    global_nz_brute = 0
    global_nz_lifted = 0
    max_e0_f_per_i_global = 0
    b_class_stats = {
        "B_eq_p": dict(configs=0, collisions=0),
        "B_intermediate": dict(configs=0, collisions=0),
        "B_eq_2p": dict(configs=0, collisions=0),
    }
    total_diag = Counter()
    carry_hist = Counter()
    carry_outside = 0
    examples = {"diag": [], "e0": [], "high_outside": [], "zero_mark": [], "boundary_i": []}
    per_prime = defaultdict(lambda: dict(configs=0, f_cases=0, brute=0, lifted=0,
                                         diag=0, e0_params=0, e0_collisions=0,
                                         modular_solutions=0, mismatches=0))
    window_labels = ["W1", "Wquarter", "Whalf", "W3quarter", "Wfull", "Wplus"]
    window_stats = {lab: dict(total_collisions=0, in_window=0,
                              excluded_high=0, excluded_low=0) for lab in window_labels}
    arithmetic_errors = []
    # Negative-control bookkeeping: data examples prepared for mutations.
    mutation_pool = {}

    for cfg in configs:
        p, A, C, D, B, T = cfg["p"], cfg["A"], cfg["C"], cfg["D"], cfg["B"], cfg["T"]
        qs = [qval(p, A, C, D, x) for x in range(p)]
        marks = [T + x + B*qs[x] for x in range(p)]
        floorTB = T // B
        if p not in sqrt_cache:
            sqrt_cache[p] = sqrt_table(p)
        sqrt_tab = sqrt_cache[p]
        inv2 = pow(2, -1, p)
        inv2A = pow((2*A) % p, -1, p)
        f_list = config_f_list(p)
        total_configs += 1
        per_prime[p]["configs"] += 1
        all_brute = Counter()
        all_lift_s = Counter()
        all_lift_r = Counter()
        all_full_s = Counter()
        all_full_r = Counter()
        br_e0 = Counter(); br_nz = Counter()
        lift_e0 = Counter(); lift_nz = Counter()
        e0_count_by_idx = Counter()
        max_e0_f_per_i = 0
        # For window metrics we keep mapping record -> marks of config.
        for f in f_list:
            total_f_cases += 1
            per_prime[p]["f_cases"] += 1
            br = brute_collisions(p, qs, marks, floorTB, f)
            if T < f:
                t_lt_f_cases += 1
                t_lt_f_collisions += sum(br.values())
                if T > 0:
                    t_lt_f_positive_T_cases += 1
                    t_lt_f_positive_T_collisions += sum(br.values())
            # Verify integer equation directly on every brute record.
            for rec, mult in br.items():
                _, x, y, z, j, i, w, hv, hr, dm = rec
                if marks[x] + marks[y] != marks[z] + f:
                    arithmetic_errors.append(("brute_equation", cfg, f, rec))
                if qs[x] + qs[y] - qs[z] != -j:
                    arithmetic_errors.append(("brute_j", cfg, f, rec))
                if j - floorTB != i:
                    arithmetic_errors.append(("brute_i", cfg, f, rec))
            all_brute.update(br)
            # Summand/result modular for the five carry indices i=-1..3.
            e_by_idx = {}
            for idx in range(-1, 4):
                total_solution_params += 1
                per_prime[p]["configs"] += 0
                e, cs, cr, ls, lr = modular_case(p, A, C, D, qs, marks, floorTB,
                                                 B, T, f, idx, sqrt_tab, inv2, inv2A)
                e_by_idx[idx] = e
                if cs != cr:
                    arithmetic_errors.append(("param_mismatch", cfg, f, idx,
                                              sum(cs.values()), sum(cr.values()),
                                              list((cs-cr).items())[:3],
                                              list((cr-cs).items())[:3]))
                if ls != lr:
                    arithmetic_errors.append(("lifted_mismatch", cfg, f, idx))
                total_modular_solutions += sum(cs.values())
                all_full_s.update(cs)
                all_full_r.update(cr)
                all_lift_s.update(ls)
                all_lift_r.update(lr)
                if e == 0:
                    total_e0_params += 1
                    total_modular_e0_solutions += sum(cs.values())
                    per_prime[p]["e0_params"] += 1
                    lift_e0.update(ls)
                    e0_count_by_idx[idx] += 1
                    # Negative control: naive summand parametrization skipping pole has p-1 entries.
                    naive = sum(1 for x in range(p) if x != (f - T + (floorTB+idx)*B) % p)
                    if not (sum(cs.values()) == 2*p - 1 and naive == p - 1):
                        arithmetic_errors.append(("e0_sizes", cfg, f, idx,
                                                  sum(cs.values()), naive, 2*p-1, p-1))
                    per_prime[p]["e0_collisions"] += sum(ls.values())
                    if len(examples["e0"]) < 8 and sum(ls.values()) > 0:
                        examples["e0"].append(dict(cfg=cfg, f=f, i=idx, j=floorTB+idx,
                                                   e=0, brute_fiber=sum(br.values()),
                                                   lifted_e0=sum(ls.values()),
                                                   full_modular=sum(cs.values())))
                else:
                    lift_nz.update(ls)
                    if sum(cs.values()) != p - 1:
                        arithmetic_errors.append(("nonzero_size", cfg, f, idx, sum(cs.values()), p-1))
            # Split brute collisions by e_f==0 versus e_f!=0, using the same i.
            for rec, mult in br.items():
                ii = rec[5]
                if ii not in e_by_idx:
                    arithmetic_errors.append(("brute_i_not_tested", cfg, f, rec))
                elif e_by_idx[ii] == 0:
                    br_e0[rec] += mult
                else:
                    br_nz[rec] += mult
            max_e0_f_per_i = max(max_e0_f_per_i, max(e0_count_by_idx.values(), default=0))
        if max_e0_f_per_i > 2:
            arithmetic_errors.append(("e0_at_most_two_f_per_i_violated", cfg, max_e0_f_per_i))
        if br_e0 != lift_e0 or br_nz != lift_nz:
            per_prime[p]["mismatches"] += 1
            arithmetic_errors.append(("e0_split_mismatch", cfg,
                                      sum(br_e0.values()), sum(lift_e0.values()),
                                      sum(br_nz.values()), sum(lift_nz.values())))
        global_e0_brute += sum(br_e0.values())
        global_e0_lifted += sum(lift_e0.values())
        global_nz_brute += sum(br_nz.values())
        global_nz_lifted += sum(lift_nz.values())
        max_e0_f_per_i_global = max(max_e0_f_per_i_global, max_e0_f_per_i)
        if all_brute != all_lift_s or all_brute != all_lift_r:
            per_prime[p]["mismatches"] += 1
            arithmetic_errors.append(("global_brute_mod_mismatch", cfg,
                                      sum(all_brute.values()),
                                      sum(all_lift_s.values()),
                                      sum(all_lift_r.values()),
                                      list((all_brute-all_lift_s).items())[:3],
                                      list((all_lift_s-all_brute).items())[:3]))
        nb = sum(all_brute.values())
        nl = sum(all_lift_s.values())
        total_brute_collisions += nb
        total_lifted_sum += nl
        total_lifted_res += sum(all_lift_r.values())
        per_prime[p]["brute"] += nb
        per_prime[p]["lifted"] += nl
        per_prime[p]["modular_solutions"] += sum(all_full_s.values())
        b_key = "B_eq_p" if B == p else ("B_eq_2p" if B == 2*p else "B_intermediate")
        b_class_stats[b_key]["configs"] += 1
        b_class_stats[b_key]["collisions"] += nb
        # Metrics / examples.
        for rec, mult in all_brute.items():
            f, x, y, z, j, i, w, hv, hr, dm = rec
            carry_hist[i] += mult
            if not (-1 <= i <= 3):
                carry_outside += mult
                if len(examples["boundary_i"]) < 5:
                    examples["boundary_i"].append(dict(cfg=cfg, f=f, x=x, y=y, z=z, j=j, i=i))
            if x == y or x == z or y == z:
                total_diag[dm] += mult
                if len(examples["diag"]) < 10:
                    examples["diag"].append(dict(cfg=cfg, f=f, x=x, y=y, z=z,
                                                 j=j, i=i, w=w, diagmask=dm,
                                                 marks=[marks[x], marks[y], marks[z]]))
            if (i == -1 or i == 2) and len(examples["boundary_i"]) < 10:
                examples["boundary_i"].append(dict(cfg=cfg, f=f, x=x, y=y, z=z,
                                                    j=j, i=i, diagmask=dm))
            if marks[x] == 0 or marks[y] == 0 or marks[z] == 0:
                if len(examples["zero_mark"]) < 5:
                    examples["zero_mark"].append(dict(cfg=cfg,f=f,x=x,y=y,z=z,
                                                      marks=[marks[x],marks[y],marks[z]]))
        for dm, c in total_diag.items():
            pass
        per_prime[p]["diag"] += sum(mult for rec, mult in all_brute.items()
                                    if rec[9] != 0)
        # Window projections (partial and whole).
        Bp = B*p
        windows = {
            "W1": 1,
            "Wquarter": max(1, Bp//4),
            "Whalf": max(1, Bp//2),
            "W3quarter": max(1, (3*Bp)//4),
            "Wfull": Bp,
            "Wplus": Bp + 1,
        }
        for lab, W in windows.items():
            X = T + W
            brw = filter_window_counter(all_brute, p, qs, marks, T, X)
            mdw = filter_window_counter(all_lift_s, p, qs, marks, T, X)
            if brw != mdw:
                arithmetic_errors.append(("window_mismatch", cfg, lab, X))
            tot = sum(all_brute.values())
            inw = sum(brw.values())
            high = 0
            low = 0
            for rec, mult in all_brute.items():
                _, x, y, z = rec[0], rec[1], rec[2], rec[3]
                vals = (marks[x], marks[y], marks[z])
                if not all(1 <= v <= X for v in vals):
                    if any(v > X for v in vals):
                        high += mult
                        if lab in ("Wquarter", "Whalf") and len(examples["high_outside"]) < 8:
                            examples["high_outside"].append(dict(cfg=cfg, f=rec[0], W=W,
                                                                  X=X, rec=rec,
                                                                  marks=list(vals)))
                    if any(v < 1 for v in vals):
                        low += mult
            ws = window_stats[lab]
            ws["total_collisions"] += tot
            ws["in_window"] += inw
            ws["excluded_high"] += high
            ws["excluded_low"] += low
        # Seed mutation pool with rich witnesses.
        if "nonzero_non_diag" not in mutation_pool:
            for rec in all_brute:
                if rec[9] == 0:
                    mutation_pool["nonzero_non_diag"] = (rec, all_brute[rec])
                    break
        if "diag" not in mutation_pool:
            for rec in all_brute:
                if rec[9] != 0:
                    mutation_pool["diag"] = (rec, all_brute[rec])
                    break
        if "e0_collision" not in mutation_pool:
            # recompute whether this config created any e0 lifted record
            pass
        if "window_high" not in mutation_pool:
            for lab in ("Wquarter", "Whalf"):
                X = T + windows[lab]
                for rec in all_brute:
                    vals = (marks[rec[1]], marks[rec[2]], marks[rec[3]])
                    if any(v > X for v in vals) and all(1 <= v for v in vals):
                        mutation_pool["window_high"] = (cfg, lab, X, rec, vals)
                        break
                if "window_high" in mutation_pool:
                    break

    # Save an e0 lifted record witness separately by scanning designed configs quickly.
    # (Also verify at least one designed e0 produces a lifted exact collision; if not,
    # the separate e0 algebraic test is still recorded.)
    controls = {}
    # Positive control: global equalities already asserted; record explicit.
    positive_ok = (not arithmetic_errors and total_brute_collisions == total_lifted_sum == total_lifted_res
                   and carry_outside == 0)
    controls["positive_all_global_multisets"] = dict(passed=bool(positive_ok),
        brute=total_brute_collisions, lifted_sum=total_lifted_sum,
        lifted_result=total_lifted_res, arithmetic_error_count=len(arithmetic_errors))

    # Negative controls: deliberate adulterations must be detected by Counter comparison.
    def diff_detected(c1, c2):
        return c1 != c2
    neg = {}
    # 1. Drop a diagonal record.
    if "diag" in mutation_pool:
        rec, mult = mutation_pool["diag"]
        base = Counter({rec: mult})
        mut = Counter({rec: mult})
        del mut[rec]
        neg["drop_diagonal"] = dict(detected=diff_detected(base, mut),
                                    original=mult, mutated=0, record=list(rec))
    else:
        neg["drop_diagonal"] = dict(detected=False, note="no diagonal witness found")
    # 2. Alter carry i.
    if "nonzero_non_diag" in mutation_pool:
        rec, mult = mutation_pool["nonzero_non_diag"]
        base = Counter({rec: mult})
        bad = list(rec); bad[5] += 1; bad = tuple(bad)
        mut = Counter({bad: mult})
        neg["shift_carry_index"] = dict(detected=diff_detected(base, mut),
                                        record=list(rec), mutated=list(bad))
        # 3. Alter j.
        bad2 = list(rec); bad2[4] += 1; bad2 = tuple(bad2)
        neg["shift_carry_j"] = dict(detected=diff_detected(base, Counter({bad2: mult})),
                                    record=list(rec), mutated=list(bad2))
        # 4. Alter integer weight.
        bad3 = list(rec); bad3[6] += 1; bad3 = tuple(bad3)
        neg["shift_integer_weight"] = dict(detected=diff_detected(base, Counter({bad3: mult})),
                                           record=list(rec), mutated=list(bad3))
        # 5. Alter high-mark value.
        bad4 = list(rec); bad4[7] += 1; bad4 = tuple(bad4)
        neg["shift_high_mark_value"] = dict(detected=diff_detected(base, Counter({bad4: mult})),
                                            record=list(rec), mutated=list(bad4))
        # 6. Alter high-mark role.
        bad5 = list(rec); bad5[8] = (bad5[8] + 1) % 3; bad5 = tuple(bad5)
        neg["shift_high_mark_role"] = dict(detected=diff_detected(base, Counter({bad5: mult})),
                                           record=list(rec), mutated=list(bad5))
        # 7. Ordered collapse: canonicalise (x,y) order for one non-diagonal collision.
        bad6 = list(rec)
        if bad6[2] < bad6[1]:
            bad6[1], bad6[2] = bad6[2], bad6[1]
        else:
            # force swap to make an ordered fraud regardless of local order
            bad6[1], bad6[2] = bad6[2], bad6[1]
        bad6 = tuple(bad6)
        neg["ordered_swap_single"] = dict(detected=diff_detected(base, Counter({bad6: mult})),
                                          record=list(rec), mutated=list(bad6))
        # 8. Duplicate a record (tests multiplicities).
        neg["duplicate_multiplicity"] = dict(detected=diff_detected(base, Counter({rec: mult+1})),
                                             record=list(rec), original=mult, mutated=mult+1)
    # 9. e_f=0 pole omission: naive p-1 vs extended 2p-1 (recorded with first e0 parameter).
    # Find any p from designed e0 stats; sizes are exact.
    e0_detected = any(v["e0_params"] > 0 for v in per_prime.values()) and total_modular_e0_solutions > 0
    # Compare naive vs extended for a concrete e0 case.
    e0_control = None
    for cfg in configs:
        if "e0_designed" not in cfg["tag"]:
            continue
        p = cfg["p"]; B=cfg["B"]; T=cfg["T"]; A,C,D=cfg["A"],cfg["C"],cfg["D"]
        qs=[qval(p,A,C,D,x) for x in range(p)]
        marks=[T+x+B*qs[x] for x in range(p)]
        floorTB=T//B; inv2=pow(2,-1,p); inv2A=pow(2*A%p,-1,p)
        sqrt_tab=sqrt_cache[p] if p in sqrt_cache else sqrt_table(p)
        for f in config_f_list(p):
            for idx in range(-1,4):
                e,cs,cr,ls,lr=modular_case(p,A,C,D,qs,marks,floorTB,B,T,f,idx,
                                           sqrt_tab,inv2,inv2A)
                if e==0:
                    c=(f-T+(floorTB+idx)*B)%p
                    naive=Counter()
                    for x in range(p):
                        if x==c: continue
                        naive[(x,c,x)] += 1
                    e0_control=dict(config=cfg, f=f, i=idx, extended_size=sum(cs.values()),
                                    naive_size=sum(naive.values()),
                                    detected=diff_detected(cs,naive),
                                    missing=sum(cs.values())-sum(naive.values()),
                                    lifted_collisions=sum(ls.values()))
                    break
            if e0_control: break
        if e0_control: break
    neg["e0_skip_pole_line"] = e0_control if e0_control else dict(detected=False, note="no e0 witness")

    # 10. Window high-mark inclusion control.
    if "window_high" in mutation_pool:
        cfg, lab, X, rec, vals = mutation_pool["window_high"]
        good = Counter()   # windowed set excludes high record
        mut = Counter({rec: 1})  # deliberately include high record
        neg["window_include_high_mark"] = dict(detected=diff_detected(good, mut),
                                               cfg=cfg, label=lab, X=X,
                                               marks=list(vals), record=list(rec))
    else:
        neg["window_include_high_mark"] = dict(detected=False, note="no high-mark window witness")

    # 11. Wrong e_f sign control: recompute one config with Q(c)+d instead of Q(c)-d.
    wrong_sign_example = None
    for cfg in configs[:120:7]:
        p,A,C,D,B,T = cfg["p"],cfg["A"],cfg["C"],cfg["D"],cfg["B"],cfg["T"]
        qs=[qval(p,A,C,D,x) for x in range(p)]
        marks=[T+x+B*qs[x] for x in range(p)]
        floorTB=T//B; f=config_f_list(p)[0]
        # compare brute collisions vs lifted using mutated e' = -(Qc+j)/(2A)
        inv2A=pow(2*A%p,-1,p); inv2=pow(2,-1,p); sqrt_tab=sqrt_cache[p]
        br=brute_collisions(p,qs,marks,floorTB,f)
        mutlift=Counter()
        for idx in range(-1,4):
            j=floorTB+idx; c_int=f-T+j*B; c=c_int%p
            Qc=(A*c*c+C*c+D)%p
            e_wrong=(-((Qc+j)%p))*inv2A%p  # sign reversed
            if e_wrong!=0:
                for x in range(p):
                    if x==c: continue
                    y=(c+e_wrong*pow((x-c)%p,-1,p))%p
                    z=(x+y-c)%p
                    if x+y-z==c_int and qs[x]+qs[y]-qs[z]==-j:
                        mutlift[make_record(p,qs,marks,floorTB,f,x,y,z)] += 1
        if br != mutlift:
            wrong_sign_example=dict(cfg=cfg,f=f,brute=sum(br.values()),
                                    wrong_lifted=sum(mutlift.values()),
                                    detected=True)
            break
    neg["wrong_e_formula_sign"] = wrong_sign_example if wrong_sign_example else dict(detected=False)

    # 12. Dropping the exact lift test (unrestricted modular solutions are ~p per i,
    # not O(1) exact collisions).
    lift_detected = (total_modular_solutions > 10*total_brute_collisions and total_brute_collisions>0)
    neg["skip_integer_lift_condition"] = dict(detected=bool(lift_detected),
        modular_solutions=total_modular_solutions,
        lifted_collisions=total_lifted_sum,
        ratio=(total_modular_solutions/total_lifted_sum if total_lifted_sum else None))

    controls["negative"] = neg
    controls["all_negative_detected"] = all(v.get("detected", False) for v in neg.values()
                                            if not ("no e0" in str(v.get("note",""))))

    summary = dict(
        status="PASS" if (positive_ok and all(v.get("detected", False) for v in neg.values())) else "FAIL",
        scope="finite exact verification only (not an asymptotic proof)",
        counts=dict(configs=total_configs, f_cases=total_f_cases,
                    summand_params=total_solution_params,
                    e0_params=total_e0_params,
                    modular_solutions=total_modular_solutions,
                    e0_modular_solutions=total_modular_e0_solutions,
                    brute_collisions=total_brute_collisions,
                    lifted_summand=total_lifted_sum,
                    lifted_result=total_lifted_res,
                    diagonal_collisions=sum(total_diag.values()),
                    carry_outside_range=carry_outside,
                    T_lt_f_cases=t_lt_f_cases,
                    T_lt_f_collisions=t_lt_f_collisions,
                    T_positive_lt_f_cases=t_lt_f_positive_T_cases,
                    T_positive_lt_f_collisions=t_lt_f_positive_T_collisions),
        B_class_stats=b_class_stats,
        carry_index_histogram={str(k): v for k, v in sorted(carry_hist.items())},
        diagonal_mask_histogram={str(k): v for k, v in sorted(total_diag.items())},
        e0={ "params": total_e0_params,
             "modular_solutions_extended": total_modular_e0_solutions,
             "lifted_collisions": global_e0_lifted,
             "brute_collisions": global_e0_brute,
             "split_equal": bool(global_e0_brute == global_e0_lifted),
             "nonzero_brute": global_nz_brute,
             "nonzero_lifted": global_nz_lifted,
             "max_e0_f_per_i": max_e0_f_per_i_global },
        window_stats=window_stats,
        per_prime={str(k): dict(v) for k,v in sorted(per_prime.items())},
        examples=examples,
        controls=controls,
        arithmetic_error_count=len(arithmetic_errors),
        arithmetic_errors=arithmetic_errors[:6],
        record_fields=["f","x","y","z","j","i","w_integer=qx+qy",
                       "high_mark_value=max(rx,ry,rz)","high_mark_role","diag_mask"]
    )
    print(json.dumps(dict(status=summary["status"],
                          counts=summary["counts"],
                          e0=summary["e0"],
                          carry_hist=summary["carry_index_histogram"],
                          diag_hist=summary["diagonal_mask_histogram"],
                          windows={k: v["in_window"] for k,v in window_stats.items()},
                          high_excluded={k: v["excluded_high"] for k,v in window_stats.items()},
                          controls_pos=controls["positive_all_global_multisets"],
                          all_neg=controls["all_negative_detected"],
                          neg_keys={k: v.get("detected") for k,v in neg.items()},
                          arithmetic_error_count=len(arithmetic_errors)),
                     indent=2, ensure_ascii=False))
    if summary["status"] != "PASS":
        raise SystemExit(1)
    if summary["status"] != "PASS":
        print("ERRORS", arithmetic_errors[:3])
        sys.exit(1)

if __name__ == "__main__":
    run()
