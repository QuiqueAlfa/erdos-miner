import Init
set_option linter.unusedSimpArgs false

/-!
  C26-D2: verificacion independiente en Lean 4.36 puro (solo Init, sin Mathlib).
  Cubre el nucleo algebraico/discreto de la reduccion de la Campana 26:
  * identidad exacta de completar el cuadrado (en Int y en Rat);
  * sumas de cuadrados y cota superior/inferior de H_q para listas de q naturales;
  * construccion del reparto equilibrado;
  * coeficiente lineal (p-1)/p > 0 y no nulo, con control p=3 -> 2/3;
  * desigualdad cuadratica y version discreta del Lema 4 (rama monotona y
    rama con cota de incremento total B).
  El analisis real de raices cubicas (f_{S^2}=O(m^{4/3}), C_L, etc.) no se
  formaliza aqui; se verifica en la prueba escrita y en Python.
-/

namespace C26D2

def sumZ : List Nat → Int
  | [] => 0
  | x :: xs => (x : Int) + sumZ xs

def sumSqZ : List Nat → Int
  | [] => 0
  | x :: xs => (x : Int) * (x : Int) + sumSqZ xs

def hZ (k : Nat) : Int :=
  if k % 4 = 0 then (k : Int) else (k : Int) - 1

def epsZ (k : Nat) : Int :=
  if k % 4 = 0 then 0 else 1

def sumHZ : List Nat → Int
  | [] => 0
  | x :: xs => hZ x + sumHZ xs

def sumEpsZ : List Nat → Int
  | [] => 0
  | x :: xs => epsZ x + sumEpsZ xs

def hqVal2 (l : List Nat) : Int :=
  (sumZ l) * (sumZ l) - sumSqZ l + 2 * sumHZ l

theorem int_step (x S Q n : Int) (hn : 0 < n) (h : S * S ≤ n * Q) :
    (x + S) * (x + S) ≤ (n + 1) * (x * x + Q) := by
  have hD : n * ((n + 1) * (x * x + Q) - (x + S) * (x + S))
      = (n * x - S) * (n * x - S) + (n + 1) * (n * Q - S * S) := by
    grind
  have hsq : 0 ≤ (n * x - S) * (n * x - S) := by
    have := Int.sq_nonneg (n * x - S)
    grind
  have hrem : 0 ≤ n * Q - S * S := by grind
  have hprod : 0 ≤ (n + 1) * (n * Q - S * S) :=
    Int.mul_nonneg (by omega) hrem
  have hsum : 0 ≤ (n * x - S) * (n * x - S) + (n + 1) * (n * Q - S * S) :=
    Int.add_nonneg hsq hprod
  have hmul : 0 ≤ n * ((n + 1) * (x * x + Q) - (x + S) * (x + S)) := by
    grind
  have hDnonneg : 0 ≤ (n + 1) * (x * x + Q) - (x + S) * (x + S) :=
    Int.nonneg_of_mul_nonneg_right hmul hn
  omega

theorem cauchy_list (l : List Nat) :
    (sumZ l) * (sumZ l) ≤ (l.length : Int) * sumSqZ l := by
  induction l with
  | nil => simp [sumZ, sumSqZ]
  | cons x xs ih =>
    cases xs with
    | nil => simp [sumZ, sumSqZ]
    | cons y ys =>
      simp [sumZ, sumSqZ, List.length] at ih ⊢
      have hn : (0 : Int) < ((y :: ys).length : Int) := by simp
      have hstep := int_step (x : Int) (sumZ (y :: ys)) (sumSqZ (y :: ys))
        ((y :: ys).length : Int) hn ih
      simp [List.length] at hstep ⊢
      exact hstep

theorem hZ_le (k : Nat) : hZ k ≤ (k : Int) := by
  unfold hZ
  split <;> omega

theorem sumHZ_le_sumZ (l : List Nat) : sumHZ l ≤ sumZ l := by
  induction l with
  | nil => simp [sumHZ, sumZ]
  | cons x xs ih =>
    simp [sumHZ, sumZ]
    have hx := hZ_le x
    omega

theorem hZ_add_epsZ (k : Nat) : hZ k + epsZ k = (k : Int) := by
  unfold hZ epsZ
  split
  · simp
  · rename_i hk
    have hk0 : k ≠ 0 := by
      intro hzero
      subst hzero
      simp at hk
    omega

theorem sumHZ_add_sumEpsZ (l : List Nat) :
    sumHZ l + sumEpsZ l = sumZ l := by
  induction l with
  | nil => simp [sumHZ, sumEpsZ, sumZ]
  | cons x xs ih =>
    simp [sumHZ, sumEpsZ, sumZ]
    have hx := hZ_add_epsZ x
    omega

theorem sumEpsZ_nonneg (l : List Nat) : 0 ≤ sumEpsZ l := by
  induction l with
  | nil => simp [sumEpsZ]
  | cons x xs ih =>
    simp [sumEpsZ]
    unfold epsZ
    split <;> omega

theorem epsZ_le_one (k : Nat) : epsZ k ≤ 1 := by
  unfold epsZ
  split <;> omega

theorem sumEpsZ_le_length (l : List Nat) :
    sumEpsZ l ≤ (l.length : Int) := by
  induction l with
  | nil => simp [sumEpsZ]
  | cons x xs ih =>
    simp [sumEpsZ, List.length]
    have hx := epsZ_le_one x
    omega

theorem hq_upper (l : List Nat) (q : Int)
    (hlen : (l.length : Int) = q) (hq : 0 ≤ q) :
    q * hqVal2 l ≤ (q - 1) * (sumZ l) * (sumZ l) + 2 * q * (sumZ l) := by
  have hC := cauchy_list l
  rw [hlen] at hC
  have hH := sumHZ_le_sumZ l
  have h1 : 0 ≤ q * sumSqZ l - (sumZ l) * (sumZ l) := by omega
  have h2 : 0 ≤ (sumZ l) - sumHZ l := by omega
  have h3 : 0 ≤ q * ((sumZ l) - sumHZ l) := Int.mul_nonneg hq h2
  have h4 : 0 ≤ 2 * (q * ((sumZ l) - sumHZ l)) :=
    Int.mul_nonneg (by omega) h3
  have hmain : 0 ≤ (q * sumSqZ l - (sumZ l) * (sumZ l))
      + 2 * (q * ((sumZ l) - sumHZ l)) :=
    Int.add_nonneg h1 h4
  simp [hqVal2]
  grind

theorem sumZ_append (l1 l2 : List Nat) :
    sumZ (l1 ++ l2) = sumZ l1 + sumZ l2 := by
  induction l1 with
  | nil => simp [sumZ]
  | cons x xs ih => simp [sumZ, ih]; grind

theorem sumSqZ_append (l1 l2 : List Nat) :
    sumSqZ (l1 ++ l2) = sumSqZ l1 + sumSqZ l2 := by
  induction l1 with
  | nil => simp [sumSqZ]
  | cons x xs ih => simp [sumSqZ, ih]; grind

theorem sumHZ_append (l1 l2 : List Nat) :
    sumHZ (l1 ++ l2) = sumHZ l1 + sumHZ l2 := by
  induction l1 with
  | nil => simp [sumHZ]
  | cons x xs ih => simp [sumHZ, ih]; grind

theorem sumEpsZ_append (l1 l2 : List Nat) :
    sumEpsZ (l1 ++ l2) = sumEpsZ l1 + sumEpsZ l2 := by
  induction l1 with
  | nil => simp [sumEpsZ]
  | cons x xs ih => simp [sumEpsZ, ih]; grind

theorem sumZ_replicate (n a : Nat) :
    sumZ (List.replicate n a) = (n : Int) * (a : Int) := by
  induction n with
  | zero => simp [sumZ]
  | succ k ih =>
    rw [List.replicate_succ]
    simp [sumZ, ih]
    grind

theorem sumSqZ_replicate (n a : Nat) :
    sumSqZ (List.replicate n a) = (n : Int) * (a : Int) * (a : Int) := by
  induction n with
  | zero => simp [sumSqZ]
  | succ k ih =>
    rw [List.replicate_succ]
    simp [sumSqZ, ih]
    grind

def balanced (q a r : Nat) : List Nat :=
  List.replicate r (a + 1) ++ List.replicate (q - r) a

theorem balanced_length (q a r : Nat) (hrq : r ≤ q) :
    (balanced q a r).length = q := by
  unfold balanced
  simp [List.length_append, List.length_replicate]
  omega

theorem balanced_sumZ (q a r : Nat) (hrq : r ≤ q) :
    sumZ (balanced q a r) = (q : Int) * (a : Int) + (r : Int) := by
  unfold balanced
  simp [sumZ_append, sumZ_replicate, Int.natCast_sub hrq]
  grind

theorem balanced_sumSqZ (q a r : Nat) (hrq : r ≤ q) :
    sumSqZ (balanced q a r) =
      (q : Int) * (a : Int) * (a : Int) + 2 * (r : Int) * (a : Int) + (r : Int) := by
  unfold balanced
  simp [sumSqZ_append, sumSqZ_replicate, Int.natCast_sub hrq]
  grind

theorem balanced_cauchy_excess (q a r : Nat) (hrq : r ≤ q) :
    (q : Int) * sumSqZ (balanced q a r)
      - (sumZ (balanced q a r)) * (sumZ (balanced q a r))
      = (r : Int) * ((q : Int) - (r : Int)) := by
  rw [balanced_sumZ q a r hrq, balanced_sumSqZ q a r hrq]
  grind

theorem hq_lower_exists (q N : Nat) (hqpos : 0 < q) :
    ∃ l : List Nat,
      (l.length : Int) = (q : Int) ∧
      sumZ l = (N : Int) ∧
      (q : Int) * hqVal2 l ≥
        ((q : Int) - 1) * (N : Int) * (N : Int)
          + 2 * (q : Int) * (N : Int)
          - 3 * (q : Int) * (q : Int) := by
  let a := N / q
  let r := N % q
  have hrlt : r < q := Nat.mod_lt N hqpos
  have hrq : r ≤ q := Nat.le_of_lt hrlt
  have hdiv : q * a + r = N := by
    dsimp [a, r]
    exact Nat.div_add_mod N q
  have hN : (q : Int) * (a : Int) + (r : Int) = (N : Int) := by
    have hcast := congrArg (fun t : Nat => (t : Int)) hdiv
    simp [Int.natCast_mul, Int.natCast_add] at hcast
    grind
  refine ⟨balanced q a r, ?_, ?_, ?_⟩
  · rw [balanced_length q a r hrq]
  · rw [balanced_sumZ q a r hrq]
    exact hN
  · have hsum : sumZ (balanced q a r) = (N : Int) := by
      rw [balanced_sumZ q a r hrq]
      exact hN
    have hHE := sumHZ_add_sumEpsZ (balanced q a r)
    rw [hsum] at hHE
    have hQex := balanced_cauchy_excess q a r hrq
    rw [hsum] at hQex
    have hE_nonneg := sumEpsZ_nonneg (balanced q a r)
    have hE_len := sumEpsZ_le_length (balanced q a r)
    rw [balanced_length q a r hrq] at hE_len
    have hq_nonneg : (0 : Int) ≤ (q : Int) := by omega
    have hqE_le : (q : Int) * sumEpsZ (balanced q a r)
        ≤ (q : Int) * (q : Int) :=
      Int.mul_le_mul_of_nonneg_left hE_len hq_nonneg
    have hnatprod : r * (q - r) ≤ q * q :=
      Nat.mul_le_mul hrq (Nat.sub_le q r)
    have hprodI : (r : Int) * ((q : Int) - (r : Int))
        ≤ (q : Int) * (q : Int) := by
      have hcast : ((r * (q - r) : Nat) : Int) ≤ ((q * q : Nat) : Int) := by
        exact Int.ofNat_le.mpr hnatprod
      simpa [Int.natCast_mul, Int.natCast_sub hrq] using hcast
    have hdiff : ((q : Int) - 1) * (N : Int) * (N : Int)
          + 2 * (q : Int) * (N : Int)
          - (q : Int) * hqVal2 (balanced q a r)
        = (r : Int) * ((q : Int) - (r : Int))
          + 2 * ((q : Int) * sumEpsZ (balanced q a r)) := by
      simp [hqVal2, hsum]
      grind
    have hbound : ((q : Int) - 1) * (N : Int) * (N : Int)
          + 2 * (q : Int) * (N : Int)
          - (q : Int) * hqVal2 (balanced q a r)
        ≤ 3 * (q : Int) * (q : Int) := by
      rw [hdiff]
      grind
    omega

-- Identidad de completar el cuadrado (Lema 4 / Seccion 5)

theorem completar_cuadrado_int (p m n : Int) :
    2 * p * (p - 1) * m * (n - m) + p * (p - 2) * (n - m) ^ 2
      = (p - 1) ^ 2 * n ^ 2 - (p * m - n) ^ 2 := by
  grind

theorem completar_cuadrado_rat (p m n : Rat) (hp : p ≠ 0) (hp1 : p - 1 ≠ 0) :
    m * (n - m) + ((p - 2) / (2 * (p - 1))) * (n - m) ^ 2
      = (p - 1) / (2 * p) * n ^ 2 - p / (2 * (p - 1)) * (m - n / p) ^ 2 := by
  grind

-- El coeficiente lineal (p-1)/p es estrictamente positivo y no nulo para p>=3

theorem coef_lineal_pos (p : Nat) (hp : 3 ≤ p) :
    (0 : Rat) < (((p - 1 : Nat) : Rat) / (p : Rat)) := by
  have hnum : (0 : Rat) < ((p - 1 : Nat) : Rat) :=
    Rat.natCast_pos.mpr (by omega)
  have hden : (0 : Rat) < (p : Rat) :=
    Rat.natCast_pos.mpr (by omega)
  have hinv : (0 : Rat) < (p : Rat)⁻¹ := Rat.inv_pos.mpr hden
  rw [Rat.div_def]
  exact Rat.mul_pos hnum hinv

theorem coef_lineal_ne_zero (p : Nat) (hp : 3 ≤ p) :
    (((p - 1 : Nat) : Rat) / (p : Rat)) ≠ 0 := by
  have hpos := coef_lineal_pos p hp
  intro hzero
  rw [hzero] at hpos
  exact Rat.lt_irrefl hpos

-- Control negativo interno: para p=3 el coeficiente lineal vale 2/3

theorem control_p3_lineal :
    (((3 - 1 : Nat) : Rat) / (3 : Rat)) = (2 : Rat) / 3 := by
  rfl

-- Cuadraticas: cuadrado no negativo, desigualdad -c y^2 + A y <= A^2/(4c)

theorem rat_mul_self_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := (0 : Rat)) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -x := by grind
    have hh := Rat.mul_nonneg hneg hneg
    grind

theorem quad_clear (c A y : Rat) (_hc : 0 < c) :
    4 * c * (A * y - c * y * y) ≤ A * A := by
  have hsq : 0 ≤ (A - 2 * c * y) * (A - 2 * c * y) :=
    rat_mul_self_nonneg (A - 2 * c * y)
  have hid : A * A - 4 * c * (A * y - c * y * y)
      = (A - 2 * c * y) * (A - 2 * c * y) := by
    grind
  grind

theorem quad_ineq (c A y : Rat) (hc : 0 < c) :
    -c * y * y + A * y ≤ A * A / (4 * c) := by
  have hclear := quad_clear c A y hc
  have h4c : (0 : Rat) < 4 * c := by
    have h4 : (0 : Rat) < 4 := by decide
    exact Rat.mul_pos h4 hc
  have h4cne : (4 * c) ≠ 0 := by
    intro hz
    rw [hz] at h4c
    exact Rat.lt_irrefl h4c
  apply Rat.le_of_mul_le_mul_left (c := 4 * c) ?_ h4c
  have hmul : (4 * c) * (A * A / (4 * c)) = A * A := by
    rw [Rat.div_def]
    have hinv := Rat.mul_inv_cancel (4 * c) h4cne
    grind
  rw [hmul]
  grind

theorem cp_pos (p : Nat) (hp : 3 ≤ p) :
    (0 : Rat) < (p : Rat) / (2 * ((p - 1 : Nat) : Rat)) := by
  have hp_pos : (0 : Rat) < (p : Rat) := Rat.natCast_pos.mpr (by omega)
  have hpm1 : (0 : Rat) < ((p - 1 : Nat) : Rat) :=
    Rat.natCast_pos.mpr (by omega)
  have h2 : (0 : Rat) < 2 := by decide
  have hden : (0 : Rat) < 2 * ((p - 1 : Nat) : Rat) :=
    Rat.mul_pos h2 hpm1
  have hinv : (0 : Rat) < (2 * ((p - 1 : Nat) : Rat))⁻¹ :=
    Rat.inv_pos.mpr hden
  rw [Rat.div_def]
  exact Rat.mul_pos hp_pos hinv

-- Lema 4 discreto: rama monotona m<=m0

theorem lemma4_rama_monotona
    (f : Nat → Rat) (c n0 : Rat) (m m0 : Nat)
    (hc : 0 < c) (hmono : f m ≤ f m0) :
    f m - c * ((m : Rat) - n0) ^ 2 - ((m : Rat) - n0) - f m0
      ≤ 1 / (4 * c) := by
  have hq := quad_ineq c (-1) ((m : Rat) - n0) hc
  grind

-- Lema 4 discreto: rama con cota de incremento total B y m0 a distancia <=1 de n0

theorem lemma4_rama_incremento
    (f : Nat → Rat) (c B n0 : Rat) (m m0 : Nat)
    (hc : 0 < c) (hB : 0 ≤ B)
    (hdelta : n0 - (m0 : Rat) ≤ 1)
    (hf : f m - f m0 ≤ B * ((m : Rat) - (m0 : Rat))) :
    f m - c * ((m : Rat) - n0) ^ 2 - ((m : Rat) - n0) - f m0
      ≤ B + (B - 1) ^ 2 / (4 * c) := by
  have hq := quad_ineq c (B - 1) ((m : Rat) - n0) hc
  have hstep1 : (m : Rat) - (m0 : Rat)
      ≤ ((m : Rat) - n0) + 1 := by grind
  have hstep2 := Rat.mul_le_mul_of_nonneg_left hstep1 hB
  grind

end C26D2

-- Auditoria de axiomas: solo los axiomas estandar de Init (sin sorry ni axiomas propios)
#print axioms C26D2.cauchy_list
#print axioms C26D2.hq_upper
#print axioms C26D2.hq_lower_exists
#print axioms C26D2.completar_cuadrado_int
#print axioms C26D2.completar_cuadrado_rat
#print axioms C26D2.coef_lineal_pos
#print axioms C26D2.coef_lineal_ne_zero
#print axioms C26D2.control_p3_lineal
#print axioms C26D2.cp_pos
#print axioms C26D2.quad_ineq
#print axioms C26D2.lemma4_rama_monotona
#print axioms C26D2.lemma4_rama_incremento
