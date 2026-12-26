import Init

/-!
Verificacion formal pura (Lean 4.36, sin Mathlib) de las identidades y
estimaciones principales usadas en la prueba de Erdos #1208.
-/

structure Vec4 where
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
deriving DecidableEq

def Vec4.normSq (p : Vec4) : Int :=
  p.x1 ^ 2 + p.x2 ^ 2 + p.x3 ^ 2 + p.x4 ^ 2

def Vec4.neg (p : Vec4) : Vec4 :=
  ⟨-p.x1, -p.x2, -p.x3, -p.x4⟩

/-! ### 1. Identidad de la inversa estereografica en S^3 -/

theorem stereographic_unit_sphere (u1 u2 u3 : Int) :
    (2 * u1) ^ 2 + (2 * u2) ^ 2 + (2 * u3) ^ 2
      + (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 - 1) ^ 2
      = (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + 1) ^ 2 := by
  grind

/-! ### 2. Imagen estereografica de una esfera de S^3 -/

def stereoU (u1 u2 u3 : Int) : Int :=
  u1 ^ 2 + u2 ^ 2 + u3 ^ 2

def stereoL (p : Vec4) (u1 u2 u3 : Int) : Int :=
  p.x1 * u1 + p.x2 * u2 + p.x3 * u3

/-- Numerador de `<pi_N^{-1}(u), p> - alpha`. -/
def stereoE (p : Vec4) (alpha u1 u2 u3 : Int) : Int :=
  (p.x4 - alpha) * stereoU u1 u2 u3
    + 2 * stereoL p u1 u2 u3 - (p.x4 + alpha)

/-- Expresion homogenea de la esfera imagen:
`||(p4-alpha)u + p_xyz||^2 - (S^2 - alpha^2)`. -/
def stereoSphereExpr (p : Vec4) (alpha S u1 u2 u3 : Int) : Int :=
  (p.x4 - alpha) ^ 2 * stereoU u1 u2 u3
    + 2 * (p.x4 - alpha) * stereoL p u1 u2 u3
    + (p.x1 ^ 2 + p.x2 ^ 2 + p.x3 ^ 2) - (S ^ 2 - alpha ^ 2)

theorem stereographic_sphere_image
    (p : Vec4) (alpha S u1 u2 u3 : Int)
    (hS : S > 0) (halpha : -S < alpha ∧ alpha < S)
    (hp : p.normSq = S ^ 2)
    (hpole : p.x4 - alpha ≠ 0) :
    (stereoE p alpha u1 u2 u3 = 0
        ↔ stereoSphereExpr p alpha S u1 u2 u3 = 0)
      ∧ S ^ 2 - alpha ^ 2 > 0
      ∧ (p.x4 - alpha) ^ 2 > 0 := by
  have hfac : stereoSphereExpr p alpha S u1 u2 u3
      = (p.x4 - alpha) * stereoE p alpha u1 u2 u3 := by
    simp only [stereoSphereExpr, stereoE, stereoU, stereoL, Vec4.normSq] at hp ⊢
    grind
  have hiff : stereoE p alpha u1 u2 u3 = 0
      ↔ stereoSphereExpr p alpha S u1 u2 u3 = 0 := by
    rw [hfac]
    constructor
    · intro hE
      rw [hE, Int.mul_zero]
    · intro hF
      rcases Int.mul_eq_zero.mp hF with h | h
      · exact False.elim (hpole h)
      · exact h
  have hSsq : 0 < S ^ 2 := by
    have h : 0 < S * S := Int.mul_pos hS hS
    have heq : S * S = S ^ 2 := by grind
    rwa [← heq]
  have hrad : S ^ 2 - alpha ^ 2 > 0 := by
    have h1 : 0 < S - alpha := by omega
    have h2 : 0 < S + alpha := by omega
    have hmul : 0 < (S - alpha) * (S + alpha) := Int.mul_pos h1 h2
    have heq : (S - alpha) * (S + alpha) = S ^ 2 - alpha ^ 2 := by grind
    rw [← heq]
    exact hmul
  have hden : (p.x4 - alpha) ^ 2 > 0 := by
    have hne : p.x4 - alpha ≠ 0 := hpole
    have hsign : p.x4 - alpha < 0 ∨ 0 < p.x4 - alpha := by
      by_cases hpos : 0 < p.x4 - alpha
      · exact Or.inr hpos
      · left
        omega
    rcases hsign with hlt | hgt
    · have hmul : 0 < (p.x4 - alpha) * (p.x4 - alpha) :=
        Int.mul_pos_of_neg_of_neg hlt hlt
      have heq : (p.x4 - alpha) * (p.x4 - alpha)
          = (p.x4 - alpha) ^ 2 := by grind
      rwa [← heq]
    · have hmul : 0 < (p.x4 - alpha) * (p.x4 - alpha) :=
        Int.mul_pos hgt hgt
      have heq : (p.x4 - alpha) * (p.x4 - alpha)
          = (p.x4 - alpha) ^ 2 := by grind
      rwa [← heq]
  exact ⟨hiff, hrad, hden⟩

/-! ### 3. Distincion de esferas sin antipodas -/

theorem antipode_free_spheres_distinct
    (p q : Vec4) (alpha beta S : Int)
    (hSp : p.normSq = S ^ 2)
    (hSq : q.normSq = S ^ 2)
    (hS : S > 0)
    (hnot : q ≠ p.neg)
    (hprop : ∃ a b : Int, b ≠ 0 ∧
      b * q.x1 = a * p.x1 ∧ b * q.x2 = a * p.x2 ∧
      b * q.x3 = a * p.x3 ∧ b * q.x4 = a * p.x4 ∧
      b * beta = a * alpha) :
    p = q ∧ alpha = beta := by
  rcases hprop with ⟨a, b, hb, h1, h2, h3, h4, h5⟩
  have hnorm : b ^ 2 * S ^ 2 = a ^ 2 * S ^ 2 := by
    calc
      b ^ 2 * S ^ 2 = b ^ 2 * q.normSq := by rw [hSq]
      _ = a ^ 2 * p.normSq := by
        simp only [Vec4.normSq]
        grind
      _ = a ^ 2 * S ^ 2 := by rw [hSp]
  have hSsq_ne : S ^ 2 ≠ 0 := by
    intro hz
    have hpos : 0 < S ^ 2 := by
      have h : 0 < S * S := Int.mul_pos hS hS
      have heq : S * S = S ^ 2 := by grind
      rwa [← heq]
    omega
  have hsqab : a ^ 2 = b ^ 2 := by
    have hdiff : (b ^ 2 - a ^ 2) * S ^ 2 = 0 := by grind
    rcases Int.mul_eq_zero.mp hdiff with h | h
    · have : b ^ 2 = a ^ 2 := by omega
      exact this.symm
    · exact False.elim (hSsq_ne h)
  have hfact : (a - b) * (a + b) = 0 := by
    have : a ^ 2 - b ^ 2 = 0 := by omega
    grind
  rcases Int.mul_eq_zero.mp hfact with hab | hab
  · -- a = b
    have ha : a = b := by omega
    have hq1 : q.x1 = p.x1 := by
      have hb1 := h1
      rw [ha] at hb1
      exact Int.eq_of_mul_eq_mul_left hb hb1
    have hq2 : q.x2 = p.x2 := by
      have hb2 := h2
      rw [ha] at hb2
      exact Int.eq_of_mul_eq_mul_left hb hb2
    have hq3 : q.x3 = p.x3 := by
      have hb3 := h3
      rw [ha] at hb3
      exact Int.eq_of_mul_eq_mul_left hb hb3
    have hq4 : q.x4 = p.x4 := by
      have hb4 := h4
      rw [ha] at hb4
      exact Int.eq_of_mul_eq_mul_left hb hb4
    have hpq : p = q := by
      cases p
      cases q
      simp_all
    have hαβ : alpha = beta := by
      have habasta := h5
      rw [ha] at habasta
      exact (Int.eq_of_mul_eq_mul_left hb habasta).symm
    exact ⟨hpq, hαβ⟩
  · -- a = -b, luego q = -p, contradiccion
    have hanb : a = -b := by omega
    exfalso
    apply hnot
    have hq1 : q.x1 = -p.x1 := by
      have hb1 : b * q.x1 = b * (-p.x1) := by
        calc
          b * q.x1 = a * p.x1 := h1
          _ = (-b) * p.x1 := by rw [hanb]
          _ = -(b * p.x1) := by grind
          _ = b * (-p.x1) := by grind
      exact Int.eq_of_mul_eq_mul_left hb hb1
    have hq2 : q.x2 = -p.x2 := by
      have hb2 : b * q.x2 = b * (-p.x2) := by
        calc
          b * q.x2 = a * p.x2 := h2
          _ = (-b) * p.x2 := by rw [hanb]
          _ = -(b * p.x2) := by grind
          _ = b * (-p.x2) := by grind
      exact Int.eq_of_mul_eq_mul_left hb hb2
    have hq3 : q.x3 = -p.x3 := by
      have hb3 : b * q.x3 = b * (-p.x3) := by
        calc
          b * q.x3 = a * p.x3 := h3
          _ = (-b) * p.x3 := by rw [hanb]
          _ = -(b * p.x3) := by grind
          _ = b * (-p.x3) := by grind
      exact Int.eq_of_mul_eq_mul_left hb hb3
    have hq4 : q.x4 = -p.x4 := by
      have hb4 : b * q.x4 = b * (-p.x4) := by
        calc
          b * q.x4 = a * p.x4 := h4
          _ = (-b) * p.x4 := by rw [hanb]
          _ = -(b * p.x4) := by grind
          _ = b * (-p.x4) := by grind
      exact Int.eq_of_mul_eq_mul_left hb hb4
    cases p
    cases q
    simp_all [Vec4.neg]

/-! ### 4. Cota de esperanza del Lema 3.3 -/

theorem g2_expectation_bound (m t n : Nat)
    (_hm : 1 ≤ m) (ht : 1 ≤ t) (hn : 6 * m * t ^ 3 ≤ n) :
    4 * m * t ^ 3 + 2 * m * t ^ 4 ≤ t * n := by
  have hpow : t ^ 3 ≤ t ^ 4 := by
    exact Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)
  have h4 : 4 * m * t ^ 3 ≤ 4 * m * t ^ 4 :=
    Nat.mul_le_mul_left (4 * m) hpow
  have h6 : 6 * m * t ^ 4 ≤ t * n := by
    have hmul := Nat.mul_le_mul_left t hn
    have heq : t * (6 * m * t ^ 3) = 6 * m * t ^ 4 := by grind
    rwa [heq] at hmul
  have hsplit : 4 * m * t ^ 4 + 2 * m * t ^ 4 = 6 * m * t ^ 4 := by grind
  omega

/-! ### 5. Cola diadica: 3 * sum_{j=0}^K 4^(K-j) < 4^(K+1) -/

def dyadicTailSum : Nat → Nat
  | 0 => 1
  | k + 1 => 4 * dyadicTailSum k + 1

theorem dyadic_tail_bound (K : Nat) :
    3 * dyadicTailSum K < 4 ^ (K + 1) := by
  induction K with
  | zero => decide
  | succ k ih =>
      simp only [dyadicTailSum]
      rw [Nat.pow_succ]
      omega

/-! ### 6. Comparacion de exponentes con CFGHUZ -/

theorem exponent_beats_cfghuz (d : Nat) (hd : d ≥ 3) :
    2 * (3 * d - 3) > 6 * d - 7
      ∧ 2 * 6 > 11
      ∧ 13 * 11 > 2 * 66
      ∧ 3 * 11 < 2 * 22 := by
  constructor
  · omega
  · constructor
    · decide
    · constructor
      · decide
      · decide

/-! ### 7. Unicidad de representacion en base balanceada B -/

def evalBase (B : Int) : List Int → Int
  | [] => 0
  | u :: us => u + B * evalBase B us

theorem freiman_base_B_unique (B : Int) (hB : 0 < B) :
    ∀ (us : List Int),
      (∀ u ∈ us, u.natAbs < B.natAbs) →
      evalBase B us = 0 →
      ∀ u ∈ us, u = 0 := by
  intro us
  induction us with
  | nil =>
      intro _ _ v hv
      simp at hv
  | cons u us ih =>
      intro hbound heval v hv
      have hu_bound : u.natAbs < B.natAbs := hbound u (by simp)
      have hdvd : B ∣ u := by
        refine ⟨-evalBase B us, ?_⟩
        have h := heval
        simp only [evalBase] at h
        grind
      have hu0 : u = 0 :=
        Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hu_bound
      have hrest : evalBase B us = 0 := by
        have h := heval
        simp only [evalBase] at h
        rw [hu0] at h
        have hBne : B ≠ 0 := by omega
        have hmul : B * evalBase B us = 0 := by simpa using h
        exact (Int.mul_eq_zero.mp hmul).resolve_left hBne
      by_cases hvu : v = u
      · subst hvu
        exact hu0
      · have hv_us : v ∈ us := by
          have hv_cons : v = u ∨ v ∈ us := by simpa using hv
          exact hv_cons.resolve_left hvu
        exact ih (fun w hw => hbound w (by simp [hw])) hrest v hv_us

/-! ### 8. Axiomas usados por todos los teoremas principales -/

#print axioms stereographic_unit_sphere
#print axioms stereographic_sphere_image
#print axioms antipode_free_spheres_distinct
#print axioms g2_expectation_bound
#print axioms dyadic_tail_bound
#print axioms exponent_beats_cfghuz
#print axioms freiman_base_B_unique
