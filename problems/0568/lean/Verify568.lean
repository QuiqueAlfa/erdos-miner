-- Verify568.lean
-- Pure Lean 4.36 algebraic certification for Erdos Problem #568 proof.
-- No Mathlib imports.  All rational identities are encoded as exact Nat
-- cross-multiplied equalities/inequalities.

namespace Verify568

-- ---------------------------------------------------------------------------
-- Lemma 2 recursion primitives (evaluated at a = 1, q = 3)
-- ---------------------------------------------------------------------------

def sParam (a R : Nat) : Nat := 2 ^ (a + 1) * R + 1

def baseQ1 (a q : Nat) : Nat := q + sParam a q

def baseT (a q : Nat) : Nat := 2 ^ a * baseQ1 a q + 1

def baseBetaDen (a q : Nat) : Nat := 2 ^ (a + 1) * baseT a q

def indT (a q1 : Nat) : Nat := 2 ^ (a + 1) * q1 + 1

-- k = 3 chain: R2 = 3, s2 = 13, R1 = 16, s1 = 65, q1 = R0 = 81, t = 325
def q1k3 : Nat := 3 + sParam 1 3 + sParam 1 (3 + sParam 1 3)

def beta33Den : Nat := 2 * indT 1 q1k3 * baseBetaDen 2 q1k3

def tau33Recip : Nat := 8 * beta33Den - 2

theorem s_a1_3 : sParam 1 3 = 13 := by decide
theorem s_a1_16 : sParam 1 16 = 65 := by decide
theorem q1k3_val : q1k3 = 81 := by decide
theorem t_k3_val : indT 1 q1k3 = 325 := by decide
theorem s_a2_81 : sParam 2 81 = 649 := by decide
theorem baseQ1_2_81 : baseQ1 2 81 = 730 := by decide
theorem baseT_2_81 : baseT 2 81 = 2921 := by decide
theorem baseBetaDen_2_81 : baseBetaDen 2 81 = 23368 := by decide
theorem beta33Den_chain : beta33Den = 2 * 325 * 23368 := by decide
theorem beta33Den_val : beta33Den = 15189200 := by decide
theorem tau33Recip_val : tau33Recip = 121513598 := by decide
theorem beta33_second_branch : 4 < beta33Den := by decide

-- k = 4 chain:
-- outer k=4,q=3,a=1: s3=13, s2=65, s1=325, q1=406, t=1625
-- middle k=3,q=406,a=2: s2'=3249, s1'=29241, q1'=32896, t'=263169
-- base k=2,q=32896,a=3: s''=526337, q1''=559233, t''=4473865, beta=1/71581840

def q1k4 : Nat :=
  3 + sParam 1 3 + sParam 1 (3 + sParam 1 3)
    + sParam 1 (3 + sParam 1 3 + sParam 1 (3 + sParam 1 3))

def q1mid : Nat := 406 + sParam 2 406 + sParam 2 (406 + sParam 2 406)

def betaDenMid : Nat := 2 * indT 2 q1mid * baseBetaDen 3 q1mid

def beta43Den : Nat := 2 * indT 1 q1k4 * betaDenMid

def tau43Recip : Nat := 6 * beta43Den - 1

theorem q1k4_val : q1k4 = 406 := by decide
theorem t_k4_val : indT 1 q1k4 = 1625 := by decide
theorem s_a2_406 : sParam 2 406 = 3249 := by decide
theorem s_a2_3655 : sParam 2 3655 = 29241 := by decide
theorem q1mid_val : q1mid = 32896 := by decide
theorem t_mid_val : indT 2 q1mid = 263169 := by decide
theorem s_a3_32896 : sParam 3 32896 = 526337 := by decide
theorem baseQ1_3_32896 : baseQ1 3 32896 = 559233 := by decide
theorem baseT_3_32896 : baseT 3 32896 = 4473865 := by decide
theorem baseBetaDen_3_32896 : baseBetaDen 3 32896 = 71581840 := by decide
theorem betaDenMid_chain : betaDenMid = 2 * 263169 * 71581840 := by decide
theorem betaDenMid_val : betaDenMid = 37676242501920 := by decide
theorem beta43Den_chain : beta43Den = 2 * 1625 * 37676242501920 := by decide
theorem beta43Den_val : beta43Den = 122447788131240000 := by decide
theorem tau43Recip_val : tau43Recip = 734686728787439999 := by decide
theorem beta43_second_branch : 4 < beta43Den := by decide

-- ---------------------------------------------------------------------------
-- Lemma 3: tau formulas via exact denominator arithmetic
-- ---------------------------------------------------------------------------

theorem tau33_formula_den : 8 * beta33Den - 2 = 121513598 := tau33Recip_val
theorem tau43_formula_den : 6 * beta43Den - 1 = 734686728787439999 := tau43Recip_val

-- beta(3,3) = 1/15189200 and tau(3,3) = 1/121513598
theorem beta33_exact : beta33Den = 15189200 := beta33Den_val
theorem tau33_exact : tau33Recip = 121513598 := tau33Recip_val

-- beta(4,3) = 1/122447788131240000 and tau(4,3) = 1/734686728787439999
theorem beta43_exact : beta43Den = 122447788131240000 := beta43Den_val
theorem tau43_exact : tau43Recip = 734686728787439999 := tau43Recip_val

-- ---------------------------------------------------------------------------
-- Part 2: E3 identities and margin
-- tau3 = 1/T3, a1 = tau3/(3+tau3) = 1/A3,
-- E3 = 1 + a1/2 = (2*A3+1)/(2*A3) = E3Num/E3Den.
-- ---------------------------------------------------------------------------

def T3 : Nat := 121513598
def A3 : Nat := 3 * T3 + 1
def E3Num : Nat := 2 * A3 + 1
def E3Den : Nat := 2 * A3

theorem A3_val : A3 = 364540795 := by decide
theorem E3Num_val : E3Num = 729081591 := by decide
theorem E3Den_val : E3Den = 729081590 := by decide
theorem E3_inv_diff : E3Num - E3Den = 1 := by decide
theorem A3_minus_one : A3 - 1 = 3 * T3 := by decide
theorem E3_form1 : E3Num = 2 * A3 + 1 := by decide
theorem E3_form3 : E3Num = 3 * (2 * T3 + 1) := by decide
-- (1 - a1)(1 + tau3/2) = E3, cross-multiplied
theorem E3_form2_cross :
    E3Num * (2 * T3 * A3) = E3Den * (3 * T3 * (2 * T3 + 1)) := by decide
-- 3(2+tau3)/(2(3+tau3)) = E3, cross-multiplied
theorem E3_form3_cross :
    E3Num * (2 * A3) = E3Den * (3 * (2 * T3 + 1)) := by decide
-- (3/2)/E3 = (3+tau3)/(2+tau3) = A3/(2*T3+1), cross-multiplied
theorem E3_recip_cross :
    3 * E3Den * (2 * T3 + 1) = 2 * E3Num * A3 := by decide
-- tau3/(2(2+tau3)) = 1/(4*T3+2) = 1/486054394
theorem E3_delta_max_den : 4 * T3 + 2 = 486054394 := by decide
-- 3/2 - 1/(4*T3+2) = A3/(2*T3+1), cross-multiplied
theorem E3_sub_num : 3 * (4 * T3 + 2) - 2 = 4 * A3 := by decide
theorem E3_sub_den : 2 * (4 * T3 + 2) = 4 * (2 * T3 + 1) := by decide
-- difference 3/2 - (3/2)/E3 = 3/(2*E3Num) = 1/(4*T3+2)
theorem E3_diff_recip : 2 * E3Num = 3 * (4 * T3 + 2) := by decide
-- margin > 10^{-9}: 1/(4*T3+2) > 1/10^9 and 3/(2*E3Num) > 10^{-9}
theorem E3_delta_lt : 4 * T3 + 2 < 10 ^ 9 := by decide
theorem E3_three_halves_margin : 2 * E3Num < 3 * 10 ^ 9 := by decide
-- Explicit cross-multiplied form of 3/2 - (3/2)/E3 > 10^{-9}
theorem E3_three_halves_gt : 2 * E3Num < 3 * 10 ^ 9 := by decide

-- ---------------------------------------------------------------------------
-- Part 3: E4 identities (Cases 1, 2, 3) and margin
-- tau4 = 1/T4, a2 = tau4/5, a1 = tau4/(15+tau4) = 1/A4,
-- E4 = 1 + a1/2 = (2*A4+1)/(2*A4) = E4Num/E4Den.
-- ---------------------------------------------------------------------------

def T4 : Nat := 734686728787439999
def A4 : Nat := 15 * T4 + 1
def E4Num : Nat := 2 * A4 + 1
def E4Den : Nat := 2 * A4

theorem A4_val : A4 = 11020300931811599986 := by decide
theorem E4Num_val : E4Num = 22040601863623199973 := by decide
theorem E4Den_val : E4Den = 22040601863623199972 := by decide
theorem E4_inv_diff : E4Num - E4Den = 1 := by decide
theorem A4_minus_one : A4 - 1 = 15 * T4 := by decide
theorem E4_a2_lt_half_tau : 2 * T4 < 5 * T4 := by decide
theorem E4_form1 : E4Num = 2 * A4 + 1 := by decide
theorem E4_form4 : E4Num = 3 * (10 * T4 + 1) := by decide
-- 1 + tau4/2 - 2*a2 = 1 + 1/(10*T4), with a2 = 1/(5*T4)
theorem E4_a2_common_den : 10 * T4 + 5 - 4 = 10 * T4 + 1 := by decide
-- Case 2 form (1-a1)(1+a2/2) = E4, cross-multiplied
theorem E4_form2_cross :
    E4Num * (10 * T4 * A4) = E4Den * (15 * T4 * (10 * T4 + 1)) := by decide
-- Case 3 form (1-a1)(1+tau4/2-2a2) = E4, cross-multiplied
theorem E4_form3_cross :
    E4Num * (10 * T4 * A4) = E4Den * (15 * T4 * (10 * T4 + 5 - 4)) := by decide
-- (3/2)/E4 = (15+tau4)/(10+tau4) = A4/(10*T4+1), cross-multiplied
theorem E4_recip_cross :
    3 * E4Den * (10 * T4 + 1) = 2 * E4Num * A4 := by decide
-- tau4/(2(10+tau4)) = 1/(20*T4+2) = 1/14693734575748799982
theorem E4_delta_max_den : 20 * T4 + 2 = 14693734575748799982 := by decide
-- 3/2 - 1/(20*T4+2) = A4/(10*T4+1), cross-multiplied
theorem E4_sub_num : 3 * (20 * T4 + 2) - 2 = 4 * A4 := by decide
theorem E4_sub_den : 2 * (20 * T4 + 2) = 4 * (10 * T4 + 1) := by decide
-- difference 3/2 - (3/2)/E4 = 3/(2*E4Num) = 1/(20*T4+2)
theorem E4_diff_recip : 2 * E4Num = 3 * (20 * T4 + 2) := by decide
-- margin > 3*10^{-20}: 1/(20*T4+2) > 3/10^20 and 3/(2*E4Num) > 3/10^20
theorem E4_delta_margin : 2 * E4Num < 10 ^ 20 := by decide
theorem E4_delta_margin_alt : 3 * (20 * T4 + 2) < 10 ^ 20 := by decide
-- Explicit cross-multiplied form of 3/2 - (3/2)/E4 > 3*10^{-20}
-- (cancel 3: 3/(2*E4Num) > 3/10^20 iff 10^20 > 2*E4Num)
theorem E4_three_halves_gt : 2 * E4Num < 10 ^ 20 := by decide

-- ---------------------------------------------------------------------------
-- Capacity inequalities and bipartite exponents
-- ---------------------------------------------------------------------------

theorem capacity_256_3_lt_86 : 256 < 3 * 86 := by decide
theorem capacity_512_9_lt_64 : 512 < 9 * 64 := by decide
theorem capacity_512_3_lt_171 : 512 < 3 * 171 := by decide

-- 1 + 1/24 = 25/24  (cross-multiplied: (24+1)*1 = 25*1)
theorem bipartite_one_plus : 24 + 1 = 25 := by decide
-- (3/2)/(25/24) = 36/25  (cross-multiplied: 3*24*25 = 2*25*36)
theorem bipartite_ratio : 3 * 24 * 25 = 2 * 25 * 36 := by decide
-- 3/2 - 36/25 = 3/50 (cross-multiplied)
theorem bipartite_delta : 3 * 25 - 2 * 36 = 3 := by decide
theorem bipartite_delta_den : 2 * 25 = 50 := by decide
-- 36/25 = 1.44 and 24/25 = 0.96
theorem bipartite_144 : 36 * 100 = 144 * 25 := by decide
theorem bipartite_096 : 24 * 100 = 96 * 25 := by decide

-- ---------------------------------------------------------------------------
-- Axiom audit (must report no axioms for every theorem below)
-- ---------------------------------------------------------------------------

#print axioms beta33Den_val
#print axioms beta43Den_val
#print axioms tau33_exact
#print axioms tau43_exact
#print axioms E3_form1
#print axioms E3_form2_cross
#print axioms E3_form3_cross
#print axioms E3_recip_cross
#print axioms E3_diff_recip
#print axioms E3_three_halves_margin
#print axioms E3_three_halves_gt
#print axioms E3_delta_lt
#print axioms E4_form1
#print axioms E4_form2_cross
#print axioms E4_form3_cross
#print axioms E4_recip_cross
#print axioms E4_diff_recip
#print axioms E4_delta_margin
#print axioms E4_delta_margin_alt
#print axioms E4_three_halves_gt
#print axioms capacity_256_3_lt_86
#print axioms capacity_512_9_lt_64
#print axioms capacity_512_3_lt_171
#print axioms bipartite_one_plus
#print axioms bipartite_ratio
#print axioms bipartite_delta

end Verify568
