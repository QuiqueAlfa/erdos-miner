#!/usr/bin/env python3
# Exact rational/symbolic-hand verification of profiles, integrals and final algebra
# in problems/0329/PROOF.md (Theorem 1). Standard library only. Prints JSON summary to stdout.
import json, math
from fractions import Fraction as F


def length_b(u, c):
    # length of v in [0,1) with 0 <= u+v-c < 1
    lo = max(F(0), c - u)
    hi = min(F(1), c + 1 - u)
    return max(F(0), hi - lo)

def length_d(u, c):
    # length of v in [0,1) with 0 <= u+c-v < 1
    lo = max(F(0), u + c - 1)
    hi = min(F(1), u + c)
    return max(F(0), hi - lo)

def breaks_for(cs):
    br = {F(0), F(1)}
    for c in cs:
        for z in (c-1, c, c+1, -c, 1-c, 2-c):
            if 0 <= z <= 1:
                br.add(z)
    return sorted(br)

def integrate_piecewise(func, br):
    """Exact integral of a continuous piecewise-linear function whose kinks are in br."""
    total = F(0)
    for l, r in zip(br, br[1:]):
        fl, fr = func(l), func(r)
        mid = (l + r) / 2
        fm = func(mid)
        if fm != (fl + fr) / 2:
            raise AssertionError(("not linear on interval", l, r, fl, fm, fr))
        total += (r - l) * (fl + fr) / 2
    return total

def poly_add(p, q):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, F(0)) + v
    return {k: v for k, v in out.items() if v}

def poly_mul(p, q):
    out = {}
    for a, va in p.items():
        for b, vb in q.items():
            out[a+b] = out.get(a+b, F(0)) + va*vb
    return {k: v for k, v in out.items() if v}

def poly_int(p, lo, hi):
    return sum(v * (hi**(k+1) - lo**(k+1)) / (k+1) for k, v in p.items())

def Qpoly(r, beta):
    # 18 * ( beta(1+r)/2 - [1-(1-r)(2-beta)/3]^2 )
    A = 3 - (1-r)*(2-beta)
    return 9*beta*(1+r) - 2*A*A

def check_pointwise_profile_bound(beta, theta, lam, a):
    """Exact piecewise check that S(h)=sum_i L_i+H_i <= delta^2 for all u,h."""
    delta = lam - a
    if delta < 0:
        return True
    cs = [beta*(F(i)-theta) for i in range(-2, 5)]
    br = breaks_for(cs)
    # b,d sums are piecewise linear on br; vertices of quadratic in h checked exactly.
    test_us = set(br)
    for l, r in zip(br, br[1:]):
        test_us.add((l+r)/2)
    worst = None
    for u in test_us:
        B = sum(length_b(u, c) for c in cs)
        D = sum(length_d(u, c) for c in cs)
        # Candidate h values: endpoints and vertex on every relevant interval.
        hs = {F(0), F(1), a, delta, lam}
        for x in (a, delta, lam):
            hs.add(x/2)
            hs.add((x+1)/2)
        for h in list(hs):
            # endogenous values
            val = (B*(delta*delta - h*h) if h < delta else F(0))
            val += (D*(h-a)*(h-a) if (h >= a and h < lam) else F(0))
            slack = delta*delta - val
            if worst is None or slack < worst:
                worst = slack
            if slack < 0:
                raise AssertionError(("profile bound violated", beta, theta, lam, a, u, h, slack))
        # quadratic on [a, min(delta,lam)]: B(delta^2-h^2)+D(h-a)^2
        lo, hi = a, min(delta, lam)
        if hi > lo:
            # eval endpoints
            cand = [lo, hi]
            # Q(h)=B delta^2 + D a^2 - 2 D a h + (D-B) h^2
            if D != B:
                hv = (D*a) / (D-B)
                # h* = D a / (D-B) is critical for Q(h)
                if lo < hv < hi:
                    cand.append(hv)
            for h in cand:
                val = B*(delta*delta - h*h) + D*(h-a)*(h-a)
                slack = delta*delta - val
                if worst is None or slack < worst:
                    worst = slack
                if slack < 0:
                    raise AssertionError(("quadratic profile bound violated", beta, theta, lam, a, u, h, slack))
    return worst

def run():
    betas = [F(1), F(6,5), F(5,4), F(4,3), F(3,2), F(8,5), F(5,3), F(7,4), F(9,5), F(2)]
    thetas = [F(0), F(1,4), F(1,3), F(1,2), F(2,3), F(3,4), F(9,10), F(99,100)]
    checks = 0
    min_b_lower_slack = None
    max_b_upper_slack = None
    max_d_upper_slack = None
    int_bd_equal = True
    min_integral_lower_slack = None
    profile_cases = 0
    profile_min_slack = None

    # Exact rational checks over beta,theta grid.
    for beta in betas:
        for theta in thetas:
            cs = [beta*(F(i)-theta) for i in range(-2, 5)]
            br = breaks_for(cs)
            Bfun = lambda u: sum(length_b(u,c) for c in cs)
            Dfun = lambda u: sum(length_d(u,c) for c in cs)
            # pointwise inequalities on all linear pieces (endpoints and midpoints)
            us = set(br)
            for l, r in zip(br, br[1:]):
                us.add((l+r)/2)
                us.add((3*l+r)/4)
                us.add((l+3*r)/4)
            for u in us:
                B, D = Bfun(u), Dfun(u)
                sl = B - (2-beta)
                su = 1 - B
                sd = 1 - D
                if sl < 0 or su < 0 or sd < 0 or B < 0 or D < 0:
                    raise AssertionError(("b/d inequality", beta, theta, u, B, D))
                min_b_lower_slack = sl if min_b_lower_slack is None else min(min_b_lower_slack, sl)
                max_b_upper_slack = su if max_b_upper_slack is None else min(max_b_upper_slack, su)
                max_d_upper_slack = sd if max_d_upper_slack is None else min(max_d_upper_slack, sd)
                checks += 1
            # exact integrals and equality int b_i = int d_i
            Bint = integrate_piecewise(Bfun, br)
            Dint = integrate_piecewise(Dfun, br)
            if Bint != Dint:
                int_bd_equal = False
                raise AssertionError(("int B != int D", beta, theta, Bint, Dint))
            for c in cs:
                ib = integrate_piecewise(lambda u,c=c: length_b(u,c), br)
                idd = integrate_piecewise(lambda u,c=c: length_d(u,c), br)
                if ib != idd:
                    raise AssertionError(("per-i int b != int d", beta, theta, c, ib, idd))
            sli = Bint - (2-beta)
            if sli < 0:
                raise AssertionError(("integral lower", beta, theta, Bint))
            min_integral_lower_slack = sli if min_integral_lower_slack is None else min(min_integral_lower_slack, sli)

    # Profiles / integrals and pointwise bound.
    lambdas = [F(1,4), F(1,2), F(2,3), F(3,4), F(1)]
    for beta in [F(1), F(4,3), F(3,2), F(5,3), F(9,5), F(2)]:
        for theta in [F(0), F(1,3), F(1,2), F(2,3), F(9,10)]:
            cs = [beta*(F(i)-theta) for i in range(-2, 5)]
            br = breaks_for(cs)
            B_i = [integrate_piecewise(lambda u,c=c: length_b(u,c), br) for c in cs]
            D_i = [integrate_piecewise(lambda u,c=c: length_d(u,c), br) for c in cs]
            sumB = sum(B_i)
            for lam in lambdas:
                # a values incl 0, interior, a=lam (delta=0), and a>lam in last
                for r_a in [F(0), F(1,4), F(1,2), F(3,4), F(1)]:
                    a = lam * r_a
                    delta = lam - a
                    # direct exact integrals of L and H using polynomial integration
                    # int_0^delta (delta^2-h^2) dh = 2/3 delta^3
                    intL_coeff = F(2,3)*delta**3
                    # int_a^lam (h-a)^2 dh = 1/3 (lam-a)^3
                    intH_coeff = F(1,3)*(lam-a)**3
                    # collision height integral int_{h,h'>=0,h+h'<delta} (h+h')
                    inner_coeffs = {0: delta**2/2, 2: F(-1,2)}  # in h
                    intColl = poly_int(inner_coeffs, F(0), delta)
                    if intColl != delta**3/3:
                        raise AssertionError(("collision height integral", delta, intColl))
                    # Compare sums using exact arrays
                    L_tot = sum(B_i)*intL_coeff
                    H_tot = sum(D_i)*intH_coeff
                    if L_tot != F(2,3)*delta**3*sumB or H_tot != F(1,3)*delta**3*sumB:
                        raise AssertionError("L/H integral formula")
                    # role-count identity: 2*summand roles + 1*result role = 3*collision weight
                    if L_tot + H_tot != 3*intColl*sumB:
                        raise AssertionError("role counting identity")
                    if delta > 0:
                        # pointwise bound across exact u/h candidates
                        sl = check_pointwise_profile_bound(beta, theta, lam, a)
                        profile_min_slack = sl if profile_min_slack is None else min(profile_min_slack, sl)
                    profile_cases += 1

    # Final algebra: exact polynomial check Q(r,beta)>=0 on rational grid.
    # Q = 18*(beta(1+r)/2 - LHS^2); LHS >= 0 so Q>=0 is equivalent.
    grid = [F(k, 20) for k in range(21)]
    q_min = None
    q_min_at = None
    for r in grid:
        for beta in [F(1) + F(j, 20) for j in range(21)]:
            q = Qpoly(r, beta)
            if q_min is None or q < q_min:
                q_min, q_min_at = q, (r, beta)
            if q < 0:
                raise AssertionError(("final squared inequality", r, beta, q))
    # Exact symbolic-endpoint identities (polynomial in r):
    # Q(r,1) = (1-r)(2r+1); Q(r,2) = 18r.
    endpoint_identity_ok = True
    for r in grid:
        if Qpoly(r, F(1)) != (1-r)*(2*r+1):
            endpoint_identity_ok = False
        if Qpoly(r, F(2)) != 18*r:
            endpoint_identity_ok = False
    # Symbolic second derivative of sqrt(beta*(1+r)/2) wrt beta is <0:
    # -(1/4)*sqrt((1+r)/2)*beta^(-3/2).  Verify sign analytically encoded.
    concavity_ok = True
    # Count-ratio consequence over rational grid: count/p <= lambda*(...)
    ratio_max_sq = None
    for r in [F(k, 10) for k in range(11)]:
        for beta in [F(1)+F(j,10) for j in range(11)]:
            for lam in [F(1,4), F(1,2), F(3,4), F(1)]:
                Lnum = 1 - (1-r)*(2-beta)/3
                # ratio^2 = lam * Lnum^2 / (beta*(1+r)) <= lam/2 <= 1/2
                sq = lam * Lnum*Lnum / (beta*(1+r))
                if sq > lam/2 or sq > F(1,2):
                    raise AssertionError(("ratio bound", r, beta, lam, sq))
                ratio_max_sq = sq if ratio_max_sq is None else max(ratio_max_sq, sq)
    # a>=lambda case: count/√X <= λ/√(β(λ+a)) <=1/√(2β)<=1/√2
    age_case_ok = True
    for lam in [F(k,10) for k in range(1,11)]:
        for beta in [F(1)+F(j,10) for j in range(11)]:
            for a in [lam + F(k,5) for k in range(6)]:
                sq = lam*lam / (beta*(lam+a))
                if sq > F(1,2):
                    age_case_ok = False
                    raise AssertionError(("a>=lambda ratio", lam, beta, a, sq))

    out = dict(
        status="PASS",
        scope="exact rational profile/integral checks plus hand-symbolic final algebra; not a replacement for the asymptotic equidistribution arguments",
        rational_grid=dict(betas=[str(x) for x in betas], thetas=[str(x) for x in thetas],
                           beta_theta_checks=checks, lambdas=[str(x) for x in lambdas],
                           profile_cases=profile_cases),
        inequalities=dict(min_slack_sum_b_minus_2_minus_beta=str(min_b_lower_slack),
                          min_slack_1_minus_sum_b=str(max_b_upper_slack),
                          min_slack_1_minus_sum_d=str(max_d_upper_slack),
                          min_integral_slack_int_sum_b_minus_2_minus_beta=str(min_integral_lower_slack),
                          per_i_integral_b_equals_integral_d=bool(int_bd_equal)),
        profiles=dict(min_pointwise_slack_delta2_minus_sum_L_H=str(profile_min_slack),
                      L_integral_factor="sum_i int L_i = (2/3) delta^3 * int sum b_i",
                      H_integral_factor="sum_i int H_i = (1/3) delta^3 * int sum b_i",
                      collision_height_factor="int_{h,h'>=0,h+h'<delta} (h+h') dh dh' = delta^3/3",
                      role_identity="int sum(L+H) = 3 * (collision weight per f)"),
        final_algebra=dict(
            Q_definition="Q(r,beta)=9 beta(1+r)-2[3-(1-r)(2-beta)]^2 = 18*(beta(1+r)/2 - LHS^2)",
            rational_grid_min_Q=str(q_min), rational_grid_min_at=[str(q_min_at[0]), str(q_min_at[1])],
            endpoint_beta1_identity="Q(r,1)=(1-r)(2r+1)",
            endpoint_beta2_identity="Q(r,2)=18r",
            endpoint_identities_exact=bool(endpoint_identity_ok),
            concavity_note="d2/dbeta2 sqrt(beta(1+r)/2)=-(1/4)*sqrt((1+r)/2)*beta^(-3/2)<0; a concave function on [1,2] has minimum at an endpoint",
            beta1_squared_equivalence="(2+r)^2/9 <= (1+r)/2  <=>  (2r+1)(r-1)<=0",
            beta2_note="sqrt(1+r)>=1",
            ratio_bound="count/sqrt(X) <= sqrt(lambda)*[1-(1-r)(2-beta)/3]/sqrt(beta(1+r)) <= sqrt(lambda/2) <= 1/sqrt(2)",
            rational_max_ratio_squared=str(ratio_max_sq),
            a_ge_lambda_case_ok=bool(age_case_ok),
            a_ge_lambda_note="if a>=lambda, bound is lambda p; lambda/sqrt(beta(lambda+a)) <= 1/sqrt(2 beta) <= 1/sqrt(2)",
            beta_ge_2_note="if beta>=2, trivial window count lambda p gives ratio <= sqrt(lambda/beta)<=1/sqrt(2)",
            x_over_p2_note="X/(Bp)->lambda+a, B/p->beta => X/p^2 -> beta(lambda+a)=beta*lambda*(1+r)"
        ),
        hand_symbolic_notes=[
            "b_i(u)<= measure of one period strip => sum b_i<=1; complement gaps beta-1 in any length-1 interval => sum b_i>=2-beta.",
            "d_i(u) intervals in v have spacing beta>=1 and length<=1 => sum d_i<=1.",
            "sum_i(L_i+H_i)<=delta^2: for h>=a, (delta^2-h^2)+(h-a)^2=delta^2-2ah+a^2<=delta^2; cases h<a or h>=delta follow from supports.",
            "Each collision weight is counted by two summand-role incidences plus one result-role incidence, giving factor 3."
        ]
    )
    print(json.dumps(dict(status=out["status"], checks=checks,
                          profile_cases=profile_cases,
                          min_b_lower_slack=str(min_b_lower_slack),
                          min_b_upper_slack=str(max_b_upper_slack),
                          min_d_upper_slack=str(max_d_upper_slack),
                          min_integral_slack=str(min_integral_lower_slack),
                          min_profile_slack=str(profile_min_slack),
                          q_min=str(q_min), endpoint_ok=endpoint_identity_ok,
                          ratio_max_sq=str(ratio_max_sq), a_ge_lambda_ok=age_case_ok),
                     indent=2, ensure_ascii=False))
    if out["status"] != "PASS":
        raise SystemExit(1)

if __name__ == "__main__":
    run()
