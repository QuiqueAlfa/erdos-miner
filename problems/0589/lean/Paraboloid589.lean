import Init
import Init.Grind
open Lean Grind

namespace Paraboloid589

/-!
# Erdos #589: translated paraboloid over finite fields

Pure Lean 4.36 formalization (no Mathlib).  It contains:

* `translated_paraboloid_no_three`: over any commutative ring with no zero
  divisors and with the property `a*a + b*b = 0 -> a = 0 /\ b = 0`, an affine
  line of nonzero direction meets the translated paraboloid
  `z - v.z = (x - v.x)^2 + (y - v.y)^2` in at most two points.
* The concrete finite-field instances `Fin 3`, `Fin 7`, `Fin 11`:
  the sum-of-squares hypothesis, the integer divisibility form
  `q | u1 /\ q | u2`, and the no-three-collinear theorem in `F_q^3`.
-/

/-- A point of affine 3-space over `R`. -/
structure Pt (R : Type u) where
  x : R
  y : R
  z : R

/-- The translated paraboloid `z - v.z = (x - v.x)^2 + (y - v.y)^2`. -/
def onTranslatedParaboloid {R : Type u} [CommRing R] (v p : Pt R) : Prop :=
  p.z - v.z = (p.x - v.x) * (p.x - v.x) + (p.y - v.y) * (p.y - v.y)

/-- The affine point `p0 + t*u`. -/
def affinePoint {R : Type u} [CommRing R] (p0 u : Pt R) (t : R) : Pt R :=
  ⟨p0.x + t * u.x, p0.y + t * u.y, p0.z + t * u.z⟩

/-- The quadratic equation in the line parameter `t` obtained by substituting
`p0 + t*u` into the translated paraboloid equation. -/
theorem rootEquation {R : Type u} [CommRing R] (v p0 u : Pt R) (t : R)
    (ht : onTranslatedParaboloid v (affinePoint p0 u t)) :
    (u.x * u.x + u.y * u.y) * (t * t)
      + (2 * ((p0.x - v.x) * u.x + (p0.y - v.y) * u.y) - u.z) * t
      + ((p0.x - v.x) * (p0.x - v.x) + (p0.y - v.y) * (p0.y - v.y) - (p0.z - v.z)) = 0 := by
  unfold onTranslatedParaboloid affinePoint at ht
  grind

/-- Difference of the quadratic equation at two roots. -/
theorem quad_diff {R : Type u} [CommRing R] (A B C t1 t2 : R)
    (h1 : A * (t1 * t1) + B * t1 + C = 0)
    (h2 : A * (t2 * t2) + B * t2 + C = 0) :
    (t1 - t2) * (A * (t1 + t2) + B) = 0 := by
  grind

/-- Subtracting the two linear relations in the proof yields `A*(t2-t3)=0`. -/
theorem linear_sub {R : Type u} [CommRing R] (A B t1 t2 t3 : R)
    (h12 : A * (t1 + t2) + B = 0)
    (h13 : A * (t1 + t3) + B = 0) :
    A * (t2 - t3) = 0 := by
  grind

/-- If `A*(t1+t2)+B=0` and `A=0`, then `B=0`. -/
theorem linear_B_zero {R : Type u} [CommRing R] (A B t1 t2 : R)
    (h : A * (t1 + t2) + B = 0) (hA : A = 0) : B = 0 := by
  grind

/-- `x != y` implies `x-y != 0` in any commutative ring. -/
theorem diff_ne_zero {R : Type u} [CommRing R] {x y : R} (hne : x ≠ y) : x - y ≠ 0 := by
  intro h
  apply hne
  grind

/--
Main algebraic lemma (Lemma 4.1, translated paraboloid).
If `R` is a commutative ring with no zero divisors in which a sum of two
squares vanishes only when both terms vanish, then no affine line of nonzero
direction meets the translated paraboloid in three distinct points.
-/
theorem translated_paraboloid_no_three
    {R : Type u} [CommRing R]
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0)
    (hsum : ∀ a b : R, a * a + b * b = 0 → a = 0 ∧ b = 0)
    (v p0 u : Pt R) (hu : u.x ≠ 0 ∨ u.y ≠ 0 ∨ u.z ≠ 0)
    (t1 t2 t3 : R)
    (h1 : onTranslatedParaboloid v (affinePoint p0 u t1))
    (h2 : onTranslatedParaboloid v (affinePoint p0 u t2))
    (h3 : onTranslatedParaboloid v (affinePoint p0 u t3)) :
    t1 = t2 ∨ t1 = t3 ∨ t2 = t3 := by
  by_cases h12eq : t1 = t2
  · exact Or.inl h12eq
  by_cases h13eq : t1 = t3
  · exact Or.inr (Or.inl h13eq)
  by_cases h23eq : t2 = t3
  · exact Or.inr (Or.inr h23eq)
  exfalso
  have ht12 : t1 - t2 ≠ 0 := diff_ne_zero h12eq
  have ht13 : t1 - t3 ≠ 0 := diff_ne_zero h13eq
  have ht23 : t2 - t3 ≠ 0 := diff_ne_zero h23eq
  let A : R := u.x * u.x + u.y * u.y
  let B : R := 2 * ((p0.x - v.x) * u.x + (p0.y - v.y) * u.y) - u.z
  let C : R := (p0.x - v.x) * (p0.x - v.x) + (p0.y - v.y) * (p0.y - v.y) - (p0.z - v.z)
  have hP1 : A * (t1 * t1) + B * t1 + C = 0 := by
    simpa [A, B, C] using rootEquation v p0 u t1 h1
  have hP2 : A * (t2 * t2) + B * t2 + C = 0 := by
    simpa [A, B, C] using rootEquation v p0 u t2 h2
  have hP3 : A * (t3 * t3) + B * t3 + C = 0 := by
    simpa [A, B, C] using rootEquation v p0 u t3 h3
  have hd12 : (t1 - t2) * (A * (t1 + t2) + B) = 0 := quad_diff A B C t1 t2 hP1 hP2
  have hd13 : (t1 - t3) * (A * (t1 + t3) + B) = 0 := quad_diff A B C t1 t3 hP1 hP3
  have hL12 : A * (t1 + t2) + B = 0 := by
    rcases hdom _ _ hd12 with h | h
    · exact absurd h ht12
    · exact h
  have hL13 : A * (t1 + t3) + B = 0 := by
    rcases hdom _ _ hd13 with h | h
    · exact absurd h ht13
    · exact h
  have hAdiff : A * (t2 - t3) = 0 := linear_sub A B t1 t2 t3 hL12 hL13
  have hA0 : A = 0 := by
    rcases hdom _ _ hAdiff with h | h
    · exact h
    · exact absurd h ht23
  have hB0 : B = 0 := linear_B_zero A B t1 t2 hL12 hA0
  have hAexp : u.x * u.x + u.y * u.y = 0 := by simpa [A] using hA0
  have hux : u.x = 0 := (hsum u.x u.y hAexp).1
  have huy : u.y = 0 := (hsum u.x u.y hAexp).2
  have hBexp : 2 * ((p0.x - v.x) * u.x + (p0.y - v.y) * u.y) - u.z = 0 := by
    simpa [B] using hB0
  have huz : u.z = 0 := by grind
  rcases hu with hx | hy | hz
  · exact hx hux
  · exact hy huy
  · exact hz huz

/-! ## Concrete finite field instances `F_q`, q = 3, 7, 11 -/

/-- Reduction of a natural number modulo `q` as an element of `Fin q`. -/
def modFin (q : Nat) [NeZero q] (a : Nat) : Fin q :=
  ⟨a % q, Nat.mod_lt a (Nat.pos_of_ne_zero (NeZero.ne q))⟩

theorem modFin_add (q : Nat) [NeZero q] (a b : Nat) :
    modFin q (a + b) = modFin q a + modFin q b := by
  apply Fin.ext
  simp [modFin, Fin.val_add, Nat.add_mod]

theorem modFin_mul (q : Nat) [NeZero q] (a b : Nat) :
    modFin q (a * b) = modFin q a * modFin q b := by
  apply Fin.ext
  simp [modFin, Fin.val_mul, Nat.mul_mod]

theorem modFin_eq_zero_iff_dvd (q : Nat) [NeZero q] (a : Nat) :
    modFin q a = 0 ↔ q ∣ a := by
  constructor
  · intro h
    have hv : a % q = 0 := by
      have h' := congrArg Fin.val h
      simpa [modFin, Fin.val_zero] using h'
    exact Nat.dvd_iff_mod_eq_zero.mpr hv
  · intro h
    have hv : a % q = 0 := Nat.dvd_iff_mod_eq_zero.mp h
    apply Fin.ext
    simp [modFin, hv, Fin.val_zero]

-- No zero divisors in Fin q for q = 3, 7, 11.
theorem noZeroDivisors_Fin3 : ∀ x y : Fin 3, x * y = 0 → x = 0 ∨ y = 0 := by
  decide +revert
theorem noZeroDivisors_Fin7 : ∀ x y : Fin 7, x * y = 0 → x = 0 ∨ y = 0 := by
  decide +revert
theorem noZeroDivisors_Fin11 : ∀ x y : Fin 11, x * y = 0 → x = 0 ∨ y = 0 := by
  decide +revert

-- The hypothesis `a^2 + b^2 = 0 -> a = 0 /\ b = 0` in F_q for q = 3, 7, 11.
theorem sumSquares_Fin3 : ∀ a b : Fin 3, a * a + b * b = 0 → a = 0 ∧ b = 0 := by
  decide +revert
theorem sumSquares_Fin7 : ∀ a b : Fin 7, a * a + b * b = 0 → a = 0 ∧ b = 0 := by
  decide +revert
theorem sumSquares_Fin11 : ∀ a b : Fin 11, a * a + b * b = 0 → a = 0 ∧ b = 0 := by
  decide +revert

-- Integer divisibility form: q | u1 and q | u2 for q = 3, 7, 11.
theorem sumSquares_mod3_dvd (a b : Nat)
    (h : (a * a + b * b) % 3 = 0) : 3 ∣ a ∧ 3 ∣ b := by
  have h0 : modFin 3 (a * a + b * b) = 0 := by
    apply Fin.ext
    simp [modFin, h, Fin.val_zero]
  have hsq : modFin 3 a * modFin 3 a + modFin 3 b * modFin 3 b = 0 := by
    rw [← modFin_mul, ← modFin_mul, ← modFin_add]
    exact h0
  have hres := sumSquares_Fin3 (modFin 3 a) (modFin 3 b) hsq
  exact ⟨(modFin_eq_zero_iff_dvd 3 a).mp hres.1,
         (modFin_eq_zero_iff_dvd 3 b).mp hres.2⟩

theorem sumSquares_mod7_dvd (a b : Nat)
    (h : (a * a + b * b) % 7 = 0) : 7 ∣ a ∧ 7 ∣ b := by
  have h0 : modFin 7 (a * a + b * b) = 0 := by
    apply Fin.ext
    simp [modFin, h, Fin.val_zero]
  have hsq : modFin 7 a * modFin 7 a + modFin 7 b * modFin 7 b = 0 := by
    rw [← modFin_mul, ← modFin_mul, ← modFin_add]
    exact h0
  have hres := sumSquares_Fin7 (modFin 7 a) (modFin 7 b) hsq
  exact ⟨(modFin_eq_zero_iff_dvd 7 a).mp hres.1,
         (modFin_eq_zero_iff_dvd 7 b).mp hres.2⟩

theorem sumSquares_mod11_dvd (a b : Nat)
    (h : (a * a + b * b) % 11 = 0) : 11 ∣ a ∧ 11 ∣ b := by
  have h0 : modFin 11 (a * a + b * b) = 0 := by
    apply Fin.ext
    simp [modFin, h, Fin.val_zero]
  have hsq : modFin 11 a * modFin 11 a + modFin 11 b * modFin 11 b = 0 := by
    rw [← modFin_mul, ← modFin_mul, ← modFin_add]
    exact h0
  have hres := sumSquares_Fin11 (modFin 11 a) (modFin 11 b) hsq
  exact ⟨(modFin_eq_zero_iff_dvd 11 a).mp hres.1,
         (modFin_eq_zero_iff_dvd 11 b).mp hres.2⟩

-- Concrete theorem in F_q^3 for q = 3, 7, 11.
theorem paraboloid_no_three_F3
    (v p0 u : Pt (Fin 3)) (hu : u.x ≠ 0 ∨ u.y ≠ 0 ∨ u.z ≠ 0)
    (t1 t2 t3 : Fin 3)
    (h1 : onTranslatedParaboloid v (affinePoint p0 u t1))
    (h2 : onTranslatedParaboloid v (affinePoint p0 u t2))
    (h3 : onTranslatedParaboloid v (affinePoint p0 u t3)) :
    t1 = t2 ∨ t1 = t3 ∨ t2 = t3 :=
  translated_paraboloid_no_three noZeroDivisors_Fin3 sumSquares_Fin3
    v p0 u hu t1 t2 t3 h1 h2 h3

theorem paraboloid_no_three_F7
    (v p0 u : Pt (Fin 7)) (hu : u.x ≠ 0 ∨ u.y ≠ 0 ∨ u.z ≠ 0)
    (t1 t2 t3 : Fin 7)
    (h1 : onTranslatedParaboloid v (affinePoint p0 u t1))
    (h2 : onTranslatedParaboloid v (affinePoint p0 u t2))
    (h3 : onTranslatedParaboloid v (affinePoint p0 u t3)) :
    t1 = t2 ∨ t1 = t3 ∨ t2 = t3 :=
  translated_paraboloid_no_three noZeroDivisors_Fin7 sumSquares_Fin7
    v p0 u hu t1 t2 t3 h1 h2 h3

theorem paraboloid_no_three_F11
    (v p0 u : Pt (Fin 11)) (hu : u.x ≠ 0 ∨ u.y ≠ 0 ∨ u.z ≠ 0)
    (t1 t2 t3 : Fin 11)
    (h1 : onTranslatedParaboloid v (affinePoint p0 u t1))
    (h2 : onTranslatedParaboloid v (affinePoint p0 u t2))
    (h3 : onTranslatedParaboloid v (affinePoint p0 u t3)) :
    t1 = t2 ∨ t1 = t3 ∨ t2 = t3 :=
  translated_paraboloid_no_three noZeroDivisors_Fin11 sumSquares_Fin11
    v p0 u hu t1 t2 t3 h1 h2 h3

end Paraboloid589

-- Axiom audit: all main theorems below depend only on standard Lean axioms.
#print axioms Paraboloid589.translated_paraboloid_no_three
#print axioms Paraboloid589.noZeroDivisors_Fin3
#print axioms Paraboloid589.noZeroDivisors_Fin7
#print axioms Paraboloid589.noZeroDivisors_Fin11
#print axioms Paraboloid589.sumSquares_Fin3
#print axioms Paraboloid589.sumSquares_Fin7
#print axioms Paraboloid589.sumSquares_Fin11
#print axioms Paraboloid589.sumSquares_mod3_dvd
#print axioms Paraboloid589.sumSquares_mod7_dvd
#print axioms Paraboloid589.sumSquares_mod11_dvd
#print axioms Paraboloid589.paraboloid_no_three_F3
#print axioms Paraboloid589.paraboloid_no_three_F7
#print axioms Paraboloid589.paraboloid_no_three_F11
