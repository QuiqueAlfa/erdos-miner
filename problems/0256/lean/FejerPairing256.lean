/-!
Fejer-paired subset construction and arithmetic certificates for Erdos #256.
Pure Lean 4.36 core, no Mathlib.
-/

/-- For `bits : Fin n -> Bool`, choose from the pair `{a+1, 2n-a}`:
`a+1` if `bits a = true`, and `2n-a` if `bits a = false`. -/
def choice {n : Nat} (bits : Fin n → Bool) (a : Fin n) : Nat :=
  if bits a then a.val + 1 else 2 * n - a.val

/-- Every selected exponent lies in `{1, ..., 2n}`. -/
theorem choice_bounds {n : Nat} (bits : Fin n → Bool) (a : Fin n) :
    1 <= choice bits a ∧ choice bits a <= 2 * n := by
  have ha : a.val < n := a.isLt
  unfold choice
  split <;> constructor <;> omega

/-- Distinct indices choose distinct exponents. -/
theorem choice_inj {n : Nat} (bits : Fin n → Bool) {a b : Fin n}
    (h : choice bits a = choice bits b) : a = b := by
  have ha : a.val < n := a.isLt
  have hb : b.val < n := b.isLt
  unfold choice at h
  cases hA : bits a <;> cases hB : bits b <;> simp [hA, hB] at h
  all_goals exact Fin.ext (by omega)

/-- Distinctness and range of the generated paired subset. -/
theorem fejer_pair_distinct {n : Nat} (bits : Fin n → Bool) :
    (∀ a : Fin n, 1 <= choice bits a ∧ choice bits a <= 2 * n) ∧
      (∀ a b : Fin n, choice bits a = choice bits b → a = b) := by
  exact ⟨choice_bounds bits, fun a b h => choice_inj bits h⟩

/-- Recursive sum over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + finSum n (fun i => f i.succ)

/-- Sum of selected degrees `D_S = sum_{i : Fin n} choice bits i`. -/
def degreeSum {n : Nat} (bits : Fin n → Bool) : Nat :=
  finSum n (choice bits)

theorem finSum_add_const (n : Nat) (f : Fin n → Nat) (c : Nat) :
    finSum n (fun i => f i + c) = finSum n f + n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i : Fin n => f i.succ)]
      grind

theorem choice_succ_eq {n : Nat} (bits : Fin (n + 1) → Bool) (i : Fin n) :
    choice bits i.succ = choice (fun j : Fin n => bits j.succ) i + 1 := by
  have hi : i.val < n := i.isLt
  unfold choice
  cases h : bits i.succ <;> simp [h]
  omega

theorem finSum_choice_succ {n : Nat} (bits : Fin (n + 1) → Bool) :
    finSum (n + 1) (choice bits) =
      choice bits 0 + finSum n (choice (fun j : Fin n => bits j.succ)) + n := by
  simp only [finSum]
  have hshift : (fun i : Fin n => choice bits i.succ) =
      (fun i : Fin n => choice (fun j : Fin n => bits j.succ) i + 1) := by
    funext i
    exact choice_succ_eq bits i
  rw [hshift, finSum_add_const]
  simp [Nat.add_assoc]

theorem degreeSum_bounds_aux (n : Nat) (bits : Fin n → Bool) :
    n * (n + 1) <= 2 * finSum n (choice bits) ∧
    2 * finSum n (choice bits) <= n * (3 * n + 1) := by
  induction n with
  | zero =>
      simp [finSum]
  | succ n ih =>
      let tail : Fin n → Bool := fun j => bits j.succ
      have htail := ih tail
      have hdecomp := finSum_choice_succ bits
      have hc := choice_bounds bits 0
      have hD : finSum (n + 1) (choice bits) =
          choice bits 0 + finSum n (choice tail) + n := hdecomp
      have hlowEq : (n + 1) * (n + 2) = n * (n + 1) + 2 * n + 2 := by grind
      have hupEq : (n + 1) * (3 * (n + 1) + 1) =
          n * (3 * n + 1) + 6 * n + 4 := by grind
      rw [hlowEq, hupEq]
      constructor <;> omega

/-- Exact degree bounds `n(n+1) <= 2 D_S <= n(3n+1)` for every paired subset. -/
theorem fejer_pair_sum_bounds (n : Nat) (_hn : 1 <= n) (bits : Fin n → Bool) :
    n * (n + 1) <= 2 * degreeSum bits ∧
    2 * degreeSum bits <= n * (3 * n + 1) :=
  degreeSum_bounds_aux n bits

theorem finSum_desc_twice (m : Nat) :
    2 * finSum m (fun i : Fin m => m - i.val) = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have h0 : (m + 1) - (0 : Fin (m + 1)).val = m + 1 := by simp
      have hshift : (fun i : Fin m => (m + 1) - (Fin.succ i).val) =
          (fun i : Fin m => m - i.val) := by
        funext i
        simp only [Fin.val_succ]
        omega
      simp only [finSum]
      rw [h0, hshift]
      grind

theorem weight_sum_nat (n : Nat) :
    finSum (2 * n) (fun i : Fin (2 * n) => 2 * n + 1 - (i.val + 1)) =
      n * (2 * n + 1) := by
  have h := finSum_desc_twice (2 * n)
  have hfun : (fun i : Fin (2 * n) => 2 * n - i.val) =
      (fun i : Fin (2 * n) => 2 * n + 1 - (i.val + 1)) := by
    funext i
    omega
  rw [hfun] at h
  have h2 : 2 * finSum (2 * n)
      (fun i : Fin (2 * n) => 2 * n + 1 - (i.val + 1)) =
      2 * (n * (2 * n + 1)) := by
    calc
      2 * finSum (2 * n) (fun i : Fin (2 * n) => 2 * n + 1 - (i.val + 1))
          = (2 * n) * (2 * n + 1) := h
      _ = 2 * (n * (2 * n + 1)) := by grind
  exact Nat.mul_left_cancel (by decide : 0 < 2) h2

theorem weight_pair_nat (n a : Nat) (_ha1 : 1 <= a) (_han : a <= n) :
    (2 * n + 1 - a) + (2 * n + 1 - (2 * n + 1 - a)) = 2 * n + 1 := by
  omega

/-- Integer form of the weight normalization identities for `N = 2n+1`. -/
theorem fejer_weight_identities (n : Nat) :
    (∀ a : Nat, 1 <= a → a <= n →
      (2 * n + 1 - a) + (2 * n + 1 - (2 * n + 1 - a)) = 2 * n + 1) ∧
    finSum (2 * n) (fun i : Fin (2 * n) => 2 * n + 1 - (i.val + 1)) =
      n * (2 * n + 1) := by
  exact ⟨fun a ha1 han => weight_pair_nat n a ha1 han, weight_sum_nat n⟩

theorem pow_two_ge_add_two_aux (k : Nat) : (k + 2) + 2 <= 2 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hstep : k + 1 + 2 = (k + 2) + 1 := by omega
      rw [hstep, Nat.pow_succ, Nat.mul_two]
      omega

/-- The algebraic inequality `m + 2 <= 2^m` for all `m >= 2`. -/
theorem pow_two_ge_add_two (m : Nat) (hm : 2 <= m) : m + 2 <= 2 ^ m := by
  have h := pow_two_ge_add_two_aux (m - 2)
  have hm' : (m - 2) + 2 = m := by omega
  rw [hm'] at h
  exact h

/-- Integer equivalent used in the monotonicity of the `u_m`. -/
theorem pow_two_mul_sub_ineq (m : Nat) (hm : 2 <= m) :
    m * (2 ^ m - 1) <= (m + 1) * (2 ^ m - 2) := by
  have h := pow_two_ge_add_two m hm
  have hX2 : 2 <= 2 ^ m := by omega
  have hX1 : 2 ^ m - 1 = (2 ^ m - 2) + 1 := by omega
  calc
    m * (2 ^ m - 1) = m * ((2 ^ m - 2) + 1) := by rw [hX1]
    _ = m * (2 ^ m - 2) + m := by rw [Nat.mul_add, Nat.mul_one]
    _ <= m * (2 ^ m - 2) + (2 ^ m - 2) := by
        exact Nat.add_le_add_left (by omega : m <= 2 ^ m - 2) _
    _ = (m + 1) * (2 ^ m - 2) := by rw [Nat.add_mul, Nat.one_mul]

/-- Exact finite arithmetic sanity check for `2 <= m <= 30`. -/
theorem sum_two_pow_bound_small :
    (List.range' 2 29).all
      (fun m => decide (m * (2 ^ m - 1) <= (m + 1) * (2 ^ m - 2))) = true := by
  decide

#print axioms choice_bounds
#print axioms choice_inj
#print axioms fejer_pair_distinct
#print axioms finSum_add_const
#print axioms degreeSum_bounds_aux
#print axioms fejer_pair_sum_bounds
#print axioms finSum_desc_twice
#print axioms weight_sum_nat
#print axioms fejer_weight_identities
#print axioms pow_two_ge_add_two
#print axioms pow_two_mul_sub_ineq
#print axioms sum_two_pow_bound_small
