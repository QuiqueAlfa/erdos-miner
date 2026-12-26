import Init.Data.Rat.Basic
import Init.Data.Rat.Lemmas

/-!
# QuadricReflection.lean

Pure Lean 4 core (no Mathlib, Lean 4.36) formalization of the algebraic
lemmas for Erdos #660 (non-spherical quadrics of revolution in R^3).

## Contents

* `master_reflection_factor` / `master_star`: the Master Reflection Identity
  for `Q(X,Y,z) = X^2 + Y^2 + lam z^2 + mu z + nu` over `Rat`, with unit
  normal `(rho, 0, e)` satisfying `rho^2 + e^2 = 1`, in the fraction-free
  (factor 2) and half-denominator forms.
* `master_reflection_homog`: an integer homogeneous (denominator-cleared)
  version valid for an arbitrary integer normal `(a,b,e)`.
* `horizontal_reflection`, `vertical_reflection`: the degenerate horizontal
  (`rho=0, e=1`) and vertical (`e=0, rho=1`) identities.
* `vertical_wrong_sign_false`: negative control proving that the opposite
  sign `+4 d (X-d)` is false (the exact identity is `-4 d (X-d)`).
* `reflection_injective_rat`: injectivity of the dual-plane map `H |-> H*`
  on non-critical tilted planes (with the offset proportionality written
  as a cross-multiplied integer/rational equation, avoiding division).
* `exponent_chain`, `exponent_delta_bounds`, `delta_cleared`: exact
  Nat/Int certificates for the exponents `6/7 > 32/39 > 7/9 > 2/3` and
  for the `delta = p/q in (0, 1/7)`, `eta = delta/33` inequalities.

Every theorem is proved by the kernel-checked `grind`/`omega`/`decide`
tactics of pure Lean 4; there are no unfinished proofs.
-/

/-! ## Quadrics and auxiliary definitions -/

/-- Quadric of revolution in rotated coordinates `(X,Y,z)` (over `Rat`). -/
def Qr (lam mu nu X Y z : Rat) : Rat :=
  X^2 + Y^2 + lam * z^2 + mu * z + nu

/-- The same quadric over `Int` (used for homogeneous clearing). -/
def Q (lam mu nu x y z : Int) : Int :=
  x^2 + y^2 + lam * z^2 + mu * z + nu

/-- Twice the numerator of the offset `d*` of `H*`. -/
def starNum (lam mu r e d : Rat) : Rat :=
  mu * e + 2 * (r^2 + lam * e^2) * d

/-- Denominator factor of the offset `d*` of `H*`. -/
def starDen (lam r e : Rat) : Rat :=
  (1 - lam) * r * e

/-! ## 1. Master Reflection Identity -/

/-- Master Reflection Identity with the doubled second bracket (no fractions):
For `L = rho*X + e*z - d`,
`Qr (X - 2 rho L) Y (z - 2 e L) - Qr X Y z
 = -2 L (2 (1-lam) rho e (e X - rho z) + mu e + 2 (rho^2 + lam e^2) d)`
whenever `rho^2 + e^2 = 1`. -/
theorem master_reflection_factor (lam mu nu X Y z rho e d : Rat)
    (hnorm : rho^2 + e^2 = 1) :
    let L : Rat := rho * X + e * z - d
    Qr lam mu nu (X - 2 * rho * L) Y (z - 2 * e * L) - Qr lam mu nu X Y z
      = -2 * L * (2 * (1 - lam) * rho * e * (e * X - rho * z)
          + mu * e + 2 * (rho^2 + lam * e^2) * d) := by
  dsimp only
  unfold Qr
  grind

/-- The Master Reflection Identity `(star)` in the exact half-denominator
form printed in Lemma 3(3):
`Q(rho_H(p)) - Q(p) = -4 L [(1-lam) rho e (e X - rho z) + mu e / 2
                           + (rho^2 + lam e^2) d]`. -/
theorem master_star (lam mu nu X Y z rho e d : Rat)
    (hnorm : rho^2 + e^2 = 1) :
    let L : Rat := rho * X + e * z - d
    Qr lam mu nu (X - 2 * rho * L) Y (z - 2 * e * L) - Qr lam mu nu X Y z
      = -4 * L * ((1 - lam) * rho * e * (e * X - rho * z)
          + mu * e / 2 + (rho^2 + lam * e^2) * d) := by
  dsimp only
  unfold Qr
  grind

/-- Homogeneous integer version with denominators cleared.

For an arbitrary integer normal `(a,b,e)` (not necessarily unit), put
`S = a^2+b^2+e^2`, `P = a*x + b*y`, `r2 = a^2+b^2`, `L = P + e*z - d`,
`tx = x*S - 2*a*L`, `ty = y*S - 2*b*L`, `tz = z*S - 2*e*L` (so
`(tx/S, ty/S, tz/S)` is the exact reflection of `(x,y,z)` across the plane
`a x + b y + e z = d`).  Then
`S^2 (Q(tx/S,ty/S,tz/S) - Q(x,y,z))
 = -2 L (2(1-lam)e(eP - r2 z) + mu e S + 2(r2 + lam e^2)d)`.
Both sides are integers; no division is used. -/
theorem master_reflection_homog (lam mu nu x y z a b e d : Int) :
    let S := a^2 + b^2 + e^2
    let P := a * x + b * y
    let L := P + e * z - d
    let r2 := a^2 + b^2
    let tx := x * S - 2 * a * L
    let ty := y * S - 2 * b * L
    let tz := z * S - 2 * e * L
    (tx^2 + ty^2 + lam * tz^2 + mu * tz * S + nu * S^2)
      - (S^2 * (x^2 + y^2 + lam * z^2) + mu * z * S^2 + nu * S^2)
    = -2 * L * (2 * (1 - lam) * e * (e * P - r2 * z)
        + mu * e * S + 2 * (r2 + lam * e^2) * d) := by
  dsimp only
  grind

/-! ## 2. Degenerate horizontal and vertical planes -/

/-- Horizontal plane `H : z = d` (`rho = 0, e = 1`):
`Q(rho_H(p)) - Q(p) = -2 (z - d) (mu + 2 lam d)`. -/
theorem horizontal_reflection (lam mu nu X Y z d : Rat) :
    Qr lam mu nu (X - 2 * (0 : Rat) * (0 * X + 1 * z - d)) Y
        (z - 2 * (1 : Rat) * (0 * X + 1 * z - d))
      - Qr lam mu nu X Y z
      = -2 * (z - d) * (mu + 2 * lam * d) := by
  unfold Qr
  grind

/-- Vertical plane `H : X = d` (`e = 0, rho = 1`):
the correct identity is `Q(rho_H(p)) - Q(p) = -4 d (X - d)`. -/
theorem vertical_reflection (lam mu nu X Y z d : Rat) :
    Qr lam mu nu (X - 2 * (1 : Rat) * (1 * X + 0 * z - d)) Y
        (z - 2 * (0 : Rat) * (1 * X + 0 * z - d))
      - Qr lam mu nu X Y z
      = -4 * d * (X - d) := by
  unfold Qr
  grind

/-- Negative control: the opposite sign `+4 d (X - d)` is false in general.
Specializing to `lam = mu = nu = 0`, `Y = 0`, `z = 0`, `X = 0`, `d = 1`,
the true difference is `Q(2,0,0) - Q(0,0,0) = 4`, while `+4 d (X-d) = -4`. -/
theorem vertical_wrong_sign_false :
    ¬ (∀ (lam mu nu X Y z d : Rat),
      Qr lam mu nu (X - 2 * (1 : Rat) * (1 * X + 0 * z - d)) Y
          (z - 2 * (0 : Rat) * (1 * X + 0 * z - d))
        - Qr lam mu nu X Y z
        = 4 * d * (X - d)) := by
  intro h
  have hv := vertical_reflection 0 0 0 0 0 0 1
  have hh := h 0 0 0 0 0 0 1
  grind

/-! ## 3. Injectivity of `H |-> H*` on non-critical tilted planes -/

/-- Injectivity of the dual-plane map on non-critical tilted planes.

Parameters of `H_i`: unit normal `(r_i c_i, r_i s_i, e_i)` with
`r_i > 0`, `e_i != 0`, `c_i^2 + s_i^2 = 1`, `r_i^2 + e_i^2 = 1`,
offset `d_i`, non-critical `r_i^2 + lam e_i^2 != 0`, and `lam != 1`.

The dual plane has canonical normal `n_i^* = (e_i c_i, e_i s_i, -r_i)` and
offset with denominator `D_i = (1-lam) r_i e_i` and numerator
`starNum = mu e_i + 2 (r_i^2 + lam e_i^2) d_i` (twice the paper's
numerator).  The hypothesis `hd` is the cross-multiplied form of
`d_2^* = sig * d_1^*`:
`starNum_2 * D_1 = sig * (starNum_1 * D_2)`.

If the dual normals and offsets are proportional by `sig in {1,-1}`, then
`sig = 1`, `r_1 = r_2`, and `(n_2, d_2) = ± (n_1, d_1)`; i.e. `H_1 = H_2`
as affine planes. -/
theorem reflection_injective_rat
    (lam mu r1 r2 e1 e2 c1 s1 c2 s2 d1 d2 sig : Rat)
    (hlam : lam ≠ 1)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0)
    (hc1 : c1^2 + s1^2 = 1) (hc2 : c2^2 + s2^2 = 1)
    (hn1 : r1^2 + e1^2 = 1) (hn2 : r2^2 + e2^2 = 1)
    (ha1 : r1^2 + lam * e1^2 ≠ 0) (ha2 : r2^2 + lam * e2^2 ≠ 0)
    (hsig : sig = 1 ∨ sig = -1)
    (h1 : e2 * c2 = sig * (e1 * c1))
    (h2 : e2 * s2 = sig * (e1 * s1))
    (h3 : -r2 = sig * (-r1))
    (hd : starNum lam mu r2 e2 d2 * starDen lam r1 e1
        = sig * (starNum lam mu r1 e1 d1 * starDen lam r2 e2)) :
    sig = 1 ∧ r1 = r2 ∧
      ((r2 * c2 = r1 * c1 ∧ r2 * s2 = r1 * s1 ∧ e2 = e1 ∧ d2 = d1) ∨
       (r2 * c2 = -(r1 * c1) ∧ r2 * s2 = -(r1 * s1)
          ∧ e2 = -e1 ∧ d2 = -d1)) := by
  have hr_eq : r2 = sig * r1 := by grind
  have hlam' : 1 - lam ≠ 0 := by grind
  have hr1ne : r1 ≠ 0 := by grind
  have hr2ne : r2 ≠ 0 := by grind
  have hD1 : starDen lam r1 e1 ≠ 0 := by
    unfold starDen; grind
  have hD2 : starDen lam r2 e2 ≠ 0 := by
    unfold starDen; grind
  have hA1ne : r1^2 + lam * e1^2 ≠ 0 := ha1
  have hA2ne : r2^2 + lam * e2^2 ≠ 0 := ha2
  rcases hsig with hs | hs
  · subst hs
    have hr12 : r2 = r1 := by grind
    have heq : e2^2 = e1^2 := by
      have hcs : e2^2 * (c2^2 + s2^2) = e1^2 * (c1^2 + s1^2) := by grind
      grind
    have hfac : (e2 - e1) * (e2 + e1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp hfac with hz | hz
    · have he21 : e2 = e1 := by grind
      have hc21 : c2 = c1 := by
        have : e1 * c2 = e1 * c1 := by grind
        grind
      have hs21 : s2 = s1 := by
        have : e1 * s2 = e1 * s1 := by grind
        grind
      have hd21 : d2 = d1 := by
        have hA2 : r2^2 + lam * e2^2 = r1^2 + lam * e1^2 := by grind
        have hnum : starNum lam mu r2 e2 d2 = starNum lam mu r1 e1 d1 := by
          have hd' := hd
          unfold starNum at hd' ⊢
          grind
        unfold starNum at hnum
        have hA1ne' := hA1ne
        have hA2ne' := hA2ne
        grind
      refine ⟨rfl, hr12.symm, Or.inl ⟨by grind, by grind, he21, hd21⟩⟩
    · have he21 : e2 = -e1 := by grind
      have hc21 : c2 = -c1 := by
        have : (-e1) * c2 = e1 * c1 := by grind
        grind
      have hs21 : s2 = -s1 := by
        have : (-e1) * s2 = e1 * s1 := by grind
        grind
      have hd21 : d2 = -d1 := by
        have hA2 : r2^2 + lam * e2^2 = r1^2 + lam * e1^2 := by grind
        have hnum : starNum lam mu r2 e2 d2 = - starNum lam mu r1 e1 d1 := by
          have hd' := hd
          unfold starNum starDen at hd'
          unfold starNum
          grind
        unfold starNum at hnum
        have hA1ne' := hA1ne
        have hA2ne' := hA2ne
        grind
      refine ⟨rfl, hr12.symm, Or.inr ⟨by grind, by grind, he21, hd21⟩⟩
  · subst hs
    grind

/-! ## 4. Exact exponent certificates -/

/-- Exact comparison `6/7 > 32/39 > 7/9 > 2/3`, cross-multiplied in `Nat`. -/
theorem exponent_chain :
    6 * 39 > 32 * 7 ∧ 32 * 9 > 7 * 39 ∧ 7 * 3 > 2 * 9 := by decide

/-- For every rational `delta = p/q` in `(0, 1/7)` (`p>0`, `q>0`, `7p<q`)
and `eta = delta/33 = p/(33q)`, the following integer-cleared inequalities
hold:

* `2 - 11 eta > 3/2`  iff  `2p < 3q`;
* `gamma_1 = 6/(2-11 eta) < 3 + delta`  iff  `18 q^2 < (3q+p)(6q-p)`;
* `gamma_2 - 2 = 11/(2-11 eta) - 2 > 7/2`  iff  `7(6q-p) < 2(21q+2p)`;
* `2 - (5/2) delta < 2`  iff  `0 < 5p`.

With `eta = p/(33q)`, `2 - 11 eta = (6q-p)/(3q)`,
`gamma_1 = 18q/(6q-p)`, and `gamma_2 - 2 = (21q+2p)/(6q-p)`. -/
theorem exponent_delta_bounds (p q : Int)
    (hp : 0 < p) (hq : 0 < q) (hdelta : 7 * p < q) :
    (2 * p < 3 * q) ∧
    (18 * q^2 < (3 * q + p) * (6 * q - p)) ∧
    (7 * (6 * q - p) < 2 * (21 * q + 2 * p)) ∧
    (0 < 5 * p) := by
  have h3q : 0 < 3 * q - p := by omega
  have hpos : 0 < p * (3 * q - p) := Int.mul_pos hp h3q
  refine ⟨by omega, ?_, by omega, by omega⟩
  have hid : (3 * q + p) * (6 * q - p) = 18 * q^2 + p * (3 * q - p) := by grind
  rw [hid]
  omega

/-- Integer-cleared form of
`(3 + delta) - (7/2)(2/7 + delta) = 2 - (5/2) delta < 2` for
`delta = p/q` with `p > 0`:
`2(3q+p) - (2q+7p) = 4q - 5p` and `4q - 5p < 4q`. -/
theorem delta_cleared (p q : Int) (hp : 0 < p) :
    2 * (3 * q + p) - (2 * q + 7 * p) = 4 * q - 5 * p ∧
    4 * q - 5 * p < 4 * q := by
  constructor <;> omega

/-! ## Axiom audit -/

#print axioms master_reflection_factor
#print axioms master_star
#print axioms master_reflection_homog
#print axioms horizontal_reflection
#print axioms vertical_reflection
#print axioms vertical_wrong_sign_false
#print axioms reflection_injective_rat
#print axioms exponent_chain
#print axioms exponent_delta_bounds
#print axioms delta_cleared
