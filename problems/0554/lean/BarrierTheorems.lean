/-
BarrierTheorems.lean -- Erdos Problem #554 (R_k(C_5)/R_k(K_3) -> 0) barrier theorems.

Pure Lean 4.36 core (no Mathlib).  Machine-checked barrier theorems:

  1. shift_graph_triangle_free
       The directed shift relation E(u,v) <=> u < v and x(u) = f(v)
       (with f(v) != x(v) for every v) has no triangle u < v < w with
       E(u,v), E(v,w), E(u,w).

  2. adaptive_game_single_label_hit_bound and adaptive_game_lower_bound
       Two-player adaptive feedback guessing game on d labels per side
       and j times (Soriano game).  Each label is guessed at most once
       along a play.  For fixed x and y_{-b}, at most one value of
       y_b in Fin j is hit by X on label b; consequently, if a pair of
       adaptive deterministic strategies wins on every (x,y), then
       j <= 2 d (for j >= 1).

  3. sphere_packing_balls_disjoint
       For Boolean finite sets S, T, U on Fin K of cardinality t, if
       |S \ T| >= d and 2r < d, no U of size t can satisfy both
       |S \ U| <= r and |T \ U| <= r (Hamming-ball disjointness via
       the set-difference triangle inequality / inclusion-exclusion).
-/
import Init
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace BarrierTheorems

universe u v

-- ---------------------------------------------------------------------------
-- Generic list / counting helpers
-- ---------------------------------------------------------------------------

theorem nodup_map_of_injective {α β : Type u} (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | a :: t, h => by
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      constructor
      · intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨b, hb, hfb⟩
        have hab : b = a := hf b a hfb
        exact h.1 (hab ▸ hb)
      · exact nodup_map_of_injective f hf h.2

theorem nodup_filter {α : Type u} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => by simp
  | a :: t, h => by
      rw [List.nodup_cons] at h
      by_cases hp : p a = true
      · rw [List.filter_cons_of_pos hp, List.nodup_cons]
        constructor
        · intro hm
          rw [List.mem_filter] at hm
          exact h.1 hm.1
        · exact nodup_filter p h.2
      · rw [List.filter_cons_of_neg hp]
        exact nodup_filter p h.2

theorem nodup_flatMap_of {α β : Type u} :
    ∀ (l : List α) (f : α → List β),
      l.Nodup →
      (∀ a, a ∈ l → (f a).Nodup) →
      (∀ a, a ∈ l → ∀ b, b ∈ l → a ≠ b → ∀ x, x ∈ f a → x ∉ f b) →
      (l.flatMap f).Nodup
  | [], f, _, _, _ => by simp
  | a :: t, f, hl, hf, hd => by
      rw [List.flatMap_cons, List.nodup_append]
      have hlt := List.nodup_cons.mp hl
      have hfa : (f a).Nodup := hf a (by simp)
      have hft : ∀ b, b ∈ t → (f b).Nodup := fun b hb => hf b (by simp [hb])
      have hdt : ∀ b, b ∈ t → ∀ c, c ∈ t → b ≠ c →
          ∀ x, x ∈ f b → x ∉ f c := fun b hb c hc => hd b (by simp [hb]) c (by simp [hc])
      have ih := nodup_flatMap_of t f hlt.2 hft hdt
      refine ⟨hfa, ih, ?_⟩
      intro x hx y hy
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨b, hb, hyb⟩
      have hab : a ≠ b := by
        intro hab
        exact hlt.1 (hab ▸ hb)
      intro hxy
      cases hxy
      exact hd a (by simp) b (by simp [hb]) hab x hx hyb

-- remove the first occurrence of a (classical decidable equality) --------

def removeFirst {α : Type u} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: t => if b = a then t else b :: removeFirst a t

theorem mem_removeFirst_of_ne {α : Type u} [DecidableEq α]
    (a b : α) (hne : b ≠ a) :
    ∀ (m : List α), b ∈ removeFirst a m ↔ b ∈ m
  | [] => by simp [removeFirst]
  | c :: t => by
      rw [removeFirst]
      by_cases hca : c = a
      · rw [if_pos hca]
        simp only [List.mem_cons]
        constructor
        · intro hbt
          exact Or.inr hbt
        · intro h
          rcases h with hbc | hbt
          · exact False.elim (hne (hbc.trans hca))
          · exact hbt
      · rw [if_neg hca]
        simp only [List.mem_cons]
        constructor
        · intro h
          rcases h with hbc | hbt
          · exact Or.inl hbc
          · exact Or.inr ((mem_removeFirst_of_ne a b hne t).1 hbt)
        · intro h
          rcases h with hbc | hbt
          · exact Or.inl hbc
          · exact Or.inr ((mem_removeFirst_of_ne a b hne t).2 hbt)

theorem length_removeFirst_of_mem {α : Type u} [DecidableEq α]
    (a : α) :
    ∀ (m : List α), a ∈ m → (removeFirst a m).length + 1 = m.length
  | [], hmem => by simp at hmem
  | b :: t, hmem => by
      rw [removeFirst]
      by_cases hba : b = a
      · rw [if_pos hba]
        simp [hba]
      · rw [if_neg hba]
        simp only [List.length_cons]
        have hat : a ∈ t := by
          rw [List.mem_cons] at hmem
          rcases hmem with hba_eq | ht
          · exact False.elim (hba hba_eq.symm)
          · exact ht
        have ih := length_removeFirst_of_mem a t hat
        omega

theorem nodup_subset_length {α : Type u} [DecidableEq α] :
    ∀ {l m : List α}, l.Nodup → (∀ x, x ∈ l → x ∈ m) → l.length ≤ m.length
  | [], m, _, _ => Nat.zero_le _
  | a :: t, m, hl, hsub => by
      rw [List.nodup_cons] at hl
      have ha_m : a ∈ m := hsub a (by simp)
      have ht_sub : ∀ x, x ∈ t → x ∈ removeFirst a m := by
        intro x hx
        have hne : x ≠ a := by
          intro hxa
          exact hl.1 (hxa ▸ hx)
        rw [mem_removeFirst_of_ne a x hne]
        exact hsub x (by simp [hx])
      have ih := nodup_subset_length hl.2 ht_sub
      have hlen := length_removeFirst_of_mem a m ha_m
      rw [List.length_cons]
      omega

-- countP union bound -------------------------------------------------------

theorem countP_or_le {α : Type u} (p q : α → Bool) :
    ∀ (l : List α),
      List.countP (fun a => p a || q a) l ≤
        List.countP p l + List.countP q l
  | [] => by simp
  | a :: t => by
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      have ih := countP_or_le p q t
      cases hp : p a <;> cases hq : q a <;> simp <;> omega

theorem countP_any_le_sum {α : Type u} :
    ∀ (preds : List (α → Bool)) (l : List α),
      List.countP (fun a => preds.any (fun p => p a)) l ≤
        (preds.map (fun p => List.countP p l)).sum
  | [], l => by simp
  | p :: ps, l => by
      have hany : (fun a => (p :: ps).any (fun q => q a)) =
          (fun a => p a || ps.any (fun q => q a)) := by
        funext a; simp
      rw [hany, List.map_cons, List.sum_cons]
      have h1 := countP_or_le p (fun a => ps.any (fun q => q a)) l
      have h2 := countP_any_le_sum ps l
      omega

theorem countP_eq_length_of_all {α : Type u} (p : α → Bool) :
    ∀ (l : List α), (∀ a, a ∈ l → p a = true) → List.countP p l = l.length
  | [], _ => by simp
  | a :: t, h => by
      rw [List.countP_cons, List.length_cons]
      have ha : p a = true := h a (by simp)
      have ht : ∀ b, b ∈ t → p b = true := fun b hb => h b (by simp [hb])
      rw [ha, countP_eq_length_of_all p t ht]
      simp

-- sum of a constant list ----------------------------------------------------

theorem sum_map_const {α : Type u} (c : Nat) :
    ∀ (l : List α), (l.map (fun _ => c)).sum = l.length * c
  | [] => by simp
  | a :: t => by
      rw [List.map_cons, List.sum_cons, List.length_cons, sum_map_const c t]
      simp [Nat.add_mul]
      omega

theorem nodup_map_of_inj_on {α β : Type u} (f : α → β) :
    ∀ {l : List α}, l.Nodup →
      (∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) →
      (l.map f).Nodup
  | [], _, _ => by simp
  | a :: t, h, hinj => by
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      constructor
      · intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨b, hb, hfb⟩
        have hab : b = a := hinj b (by simp [hb]) a (by simp) hfb
        exact h.1 (hab ▸ hb)
      · apply nodup_map_of_inj_on f h.2
        intro b hb c hc
        exact hinj b (by simp [hb]) c (by simp [hc])

theorem sum_le_length_mul {α : Type u} (f : α → Nat) :
    ∀ (l : List α) (B : Nat), (∀ x, x ∈ l → f x ≤ B) →
      (l.map f).sum ≤ l.length * B
  | [], B, _ => by simp
  | a :: t, B, h => by
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have ha : f a ≤ B := h a (by simp)
      have ht : ∀ x, x ∈ t → f x ≤ B := fun x hx => h x (by simp [hx])
      have ih := sum_le_length_mul f t B ht
      rw [Nat.add_mul]
      omega

-- ---------------------------------------------------------------------------
-- Enumerating functions Fin n → Fin j
-- ---------------------------------------------------------------------------

abbrev Vec (n j : Nat) := Fin n → Fin j

def enumVec : (n j : Nat) → List (Vec n j)
  | 0, _ => [fun i => Fin.elim0 i]
  | n + 1, j =>
      (List.finRange j).flatMap fun a =>
        (enumVec n j).map fun f =>
          fun i : Fin (n + 1) => Fin.cases a f i

theorem enumVec_complete (n j : Nat) (g : Vec n j) : g ∈ enumVec n j := by
  induction n with
  | zero =>
      have hg : g = fun i => Fin.elim0 i := by
        funext i
        exact Fin.elim0 i
      rw [hg]
      simp [enumVec]
  | succ n ih =>
      rw [enumVec, List.mem_flatMap]
      refine ⟨g 0, List.mem_finRange _, ?_⟩
      rw [List.mem_map]
      let gt : Vec n j := fun k => g k.succ
      refine ⟨gt, ih gt, ?_⟩
      funext i
      cases i using Fin.cases
      · simp
      · rename_i k
        simp [gt]

theorem enumVec_length (n j : Nat) : (enumVec n j).length = j ^ n := by
  induction n with
  | zero => simp [enumVec]
  | succ n ih =>
      rw [enumVec, List.length_flatMap]
      have hblocks : ∀ a : Fin j,
          ((enumVec n j).map fun f =>
            fun i : Fin (n + 1) =>
              Fin.cases (motive := fun _ => Fin j) a f i).length =
            (enumVec n j).length := fun a => List.length_map _
      -- rewrite the map of lengths as a constant map
      have hmap : (List.map (fun a : Fin j =>
            ((enumVec n j).map fun f =>
              fun i : Fin (n + 1) =>
                Fin.cases (motive := fun _ => Fin j) a f i).length)
            (List.finRange j)) =
          (List.finRange j).map (fun _ => (enumVec n j).length) := by
        apply List.map_congr_left
        intro a _
        exact hblocks a
      rw [hmap, sum_map_const, List.length_finRange, ih, Nat.pow_succ, Nat.mul_comm]

theorem enumVec_nodup (n j : Nat) : (enumVec n j).Nodup := by
  induction n with
  | zero => simp [enumVec]
  | succ n ih =>
      rw [enumVec]
      apply nodup_flatMap_of
      · exact List.nodup_finRange j
      · intro a _
        apply nodup_map_of_injective
        · intro f g hfg
          funext k
          have h := congrFun hfg k.succ
          simpa using h
        · exact ih
      · intro a _ b _ hab x hx hxb
        -- x has first coordinate a (membership in block a) and b (membership in block b)
        have hx0 : x 0 = a := by
          rw [List.mem_map] at hx
          rcases hx with ⟨f, _, rfl⟩
          simp
        have hxb0 : x 0 = b := by
          rw [List.mem_map] at hxb
          rcases hxb with ⟨g, _, rfl⟩
          simp
        exact hab (hx0.symm.trans hxb0)

-- ---------------------------------------------------------------------------
-- Concatenation / splitting of vectors
-- ---------------------------------------------------------------------------

def concatVec {n m j : Nat} (u : Vec n j) (v : Vec m j) : Vec (n + m) j :=
  fun k =>
    if h : k.val < n then u ⟨k.val, h⟩
    else v ⟨k.val - n, by omega⟩

theorem concatVec_left {n m j : Nat} (u : Vec n j) (v : Vec m j) (k : Fin n) :
    concatVec u v ⟨k.val, by omega⟩ = u k := by
  simp [concatVec, k.isLt]

theorem concatVec_right {n m j : Nat} (u : Vec n j) (v : Vec m j) (k : Fin m) :
    concatVec u v ⟨n + k.val, by omega⟩ = v k := by
  have hnot : ¬ (n + k.val < n) := by omega
  simp [concatVec, hnot]

theorem concatVec_left_inj {n m j : Nat} {u u' : Vec n j} {v v' : Vec m j}
    (h : concatVec u v = concatVec u' v') : u = u' := by
  funext k
  have hk := congrFun h ⟨k.val, by omega⟩
  rw [concatVec_left u v k, concatVec_left u' v' k] at hk
  exact hk

theorem concatVec_right_inj {n m j : Nat} {u u' : Vec n j} {v v' : Vec m j}
    (h : concatVec u v = concatVec u' v') : v = v' := by
  funext k
  have hk := congrFun h ⟨n + k.val, by omega⟩
  rw [concatVec_right u v k, concatVec_right u' v' k] at hk
  exact hk

-- ---------------------------------------------------------------------------
-- Adaptive two-player feedback guessing game
-- ---------------------------------------------------------------------------

-- ---------------------------------------------------------------------------
-- Pairs of vectors and their enumeration
-- ---------------------------------------------------------------------------

abbrev Pair (d j : Nat) := Vec d j × Vec d j

def splitVec {d j : Nat} (z : Vec (d + d) j) : Pair d j :=
  (fun i => z ⟨i.val, by omega⟩,
   fun i => z ⟨d + i.val, by omega⟩)

def joinVec {d j : Nat} (x y : Vec d j) : Vec (d + d) j := concatVec x y

theorem splitVec_joinVec {d j : Nat} (x y : Vec d j) :
    splitVec (joinVec x y) = (x, y) := by
  unfold splitVec joinVec
  apply Prod.ext
  · funext i
    exact concatVec_left x y i
  · funext i
    exact concatVec_right x y i

theorem splitVec_injective {d j : Nat} (z w : Vec (d + d) j)
    (h : splitVec z = splitVec w) : z = w := by
  have h1 : (fun i : Fin d => z ⟨i.val, by omega⟩) =
      (fun i : Fin d => w ⟨i.val, by omega⟩) :=
    congrArg Prod.fst h
  have h2 : (fun i : Fin d => z ⟨d + i.val, by omega⟩) =
      (fun i : Fin d => w ⟨d + i.val, by omega⟩) :=
    congrArg Prod.snd h
  funext k
  by_cases hk : k.val < d
  · have hh := congrFun h1 ⟨k.val, hk⟩
    simpa using hh
  · have hk2 : k.val - d < d := by omega
    have hh := congrFun h2 ⟨k.val - d, hk2⟩
    have hidx : (⟨d + (k.val - d), by omega⟩ : Fin (d + d)) = k := by
      apply Fin.ext
      simp
      omega
    rw [hidx] at hh
    exact hh

def enumPairs (d j : Nat) : List (Pair d j) :=
  (enumVec (d + d) j).map splitVec

theorem enumPairs_nodup (d j : Nat) : (enumPairs d j).Nodup := by
  unfold enumPairs
  apply nodup_map_of_injective splitVec
  · intro z w h
    exact splitVec_injective z w h
  · exact enumVec_nodup (d + d) j

theorem enumPairs_length (d j : Nat) : (enumPairs d j).length = j ^ (d + d) := by
  unfold enumPairs
  rw [List.length_map, enumVec_length]

theorem enumPairs_mem {d j : Nat} (p : Pair d j) : p ∈ enumPairs d j := by
  rcases p with ⟨x, y⟩
  unfold enumPairs
  rw [List.mem_map]
  refine ⟨joinVec x y, enumVec_complete (d + d) j (joinVec x y), ?_⟩
  exact splitVec_joinVec x y

-- ---------------------------------------------------------------------------
-- Deleting a coordinate and fibre keys
-- ---------------------------------------------------------------------------

def deleteCoord {d j : Nat} (b : Fin d) (y : Vec d j) : Vec (d - 1) j :=
  fun k =>
    if h : k.val < b.val then
      y ⟨k.val, by omega⟩
    else
      y ⟨k.val + 1, by omega⟩

theorem deleteCoord_eq_of_eq {d j : Nat} (b : Fin d) (y y' : Vec d j)
    (h : deleteCoord b y = deleteCoord b y') :
    ∀ c : Fin d, c ≠ b → y c = y' c := by
  intro c hc
  by_cases hcb : c.val < b.val
  · let k : Fin (d - 1) := ⟨c.val, by omega⟩
    have hk := congrFun h k
    have h1 : deleteCoord b y k = y c := by
      simp [deleteCoord, k, hcb]
    have h2 : deleteCoord b y' k = y' c := by
      simp [deleteCoord, k, hcb]
    rw [h1, h2] at hk
    exact hk
  · have hcb' : b.val < c.val := by
      have hne : c.val ≠ b.val := by
        intro heq; exact hc (Fin.ext heq)
      omega
    let k : Fin (d - 1) := ⟨c.val - 1, by omega⟩
    have hk := congrFun h k
    have hnot : ¬ (k.val < b.val) := by
      simp [k]
      omega
    have hcval : k.val + 1 = c.val := by
      simp [k]
      omega
    have h1 : deleteCoord b y k = y c := by
      simp [deleteCoord, hnot, hcval]
    have h2 : deleteCoord b y' k = y' c := by
      simp [deleteCoord, hnot, hcval]
    rw [h1, h2] at hk
    exact hk


section AdaptiveGame

abbrev Hist (d j : Nat) (t : Fin j) := Fin t → Fin d → Bool

def timeLT {j : Nat} {t : Fin j} (s : Fin t) : Fin j :=
  ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩

def hist {d j : Nat} (y : Vec d j) (t : Fin j) : Hist d j t :=
  fun s b => decide (y b = timeLT s)

def upd {d j : Nat} (y : Vec d j) (b : Fin d) (s : Fin j) : Vec d j :=
  fun c => if h : c = b then s else y c

@[simp] theorem upd_self {d j : Nat} (y : Vec d j) (b : Fin d) (s : Fin j) :
    upd y b s b = s := by
  simp [upd]

@[simp] theorem upd_ne {d j : Nat} (y : Vec d j) (b c : Fin d) (s : Fin j)
    (h : c ≠ b) : upd y b s c = y c := by
  simp [upd, h]

theorem upd_own {d j : Nat} (y : Vec d j) (b : Fin d) :
    upd y b (y b) = y := by
  funext c
  by_cases h : c = b
  · subst h; simp [upd]
  · simp [upd, h]

theorem upd_eq_of_agree {d j : Nat} {y y' : Vec d j} (b : Fin d)
    (h : ∀ c, c ≠ b → y c = y' c) :
    y' = upd y b (y' b) := by
  funext c
  by_cases hc : c = b
  · subst hc; simp [upd]
  · simp [upd, hc, h c hc]

theorem hist_upd_before {d j : Nat} (y0 : Vec d j) (b : Fin d)
    (s s' : Fin j) (hlt : s.val < s'.val) :
    hist (upd y0 b s) s = hist (upd y0 b s') s := by
  funext u c
  unfold hist
  by_cases hc : c = b
  · subst hc
    rw [upd_self, upd_self]
    have hne1 : ¬ (s = timeLT u) := by
      intro h
      have hv := congrArg Fin.val h
      have hu := u.isLt
      simp [timeLT] at hv
      omega
    have hne2 : ¬ (s' = timeLT u) := by
      intro h
      have hv := congrArg Fin.val h
      have hu := u.isLt
      simp [timeLT] at hv
      omega
    simp [hne1, hne2]
  · rw [upd_ne y0 b c s hc, upd_ne y0 b c s' hc]

abbrev Strategy (d j : Nat) :=
  Vec d j → (t : Fin j) → Hist d j t → (Fin d → Bool)

def Valid {d j : Nat} (S : Strategy d j) : Prop :=
  ∀ (own other : Vec d j) (b : Fin d) (t1 t2 : Fin j),
    S own t1 (hist other t1) b = true →
    S own t2 (hist other t2) b = true →
    t1 = t2

theorem adaptive_game_single_label_hit_bound {d j : Nat}
    (SX : Strategy d j) (hvalid : Valid SX)
    (x : Vec d j) (b : Fin d) (y0 : Vec d j) :
    ∀ s s' : Fin j,
      SX x s (hist (upd y0 b s) s) b = true →
      SX x s' (hist (upd y0 b s') s') b = true →
      s = s' := by
  intro s s' hs hs'
  rcases Nat.lt_trichotomy s.val s'.val with hlt | heq | hgt
  · have hhist := hist_upd_before y0 b s s' hlt
    have hs2 : SX x s (hist (upd y0 b s') s) b = true := by
      rw [← hhist]
      exact hs
    exact hvalid x (upd y0 b s') b s s' hs2 hs'
  · exact Fin.ext heq
  · have hhist := hist_upd_before y0 b s' s hgt
    have hs2 : SX x s' (hist (upd y0 b s) s') b = true := by
      rw [← hhist]
      exact hs'
    have heq2 := hvalid x (upd y0 b s) b s' s hs2 hs
    exact heq2.symm

-- ---------------------------------------------------------------------------
-- Hit predicates and fibre counting
-- ---------------------------------------------------------------------------

def hitXLabel {d j : Nat} (SX : Strategy d j) (b : Fin d) (p : Pair d j) : Bool :=
  (List.finRange j).any fun t =>
    SX p.1 t (hist p.2 t) b && decide (p.2 b = t)

def hitYLabel {d j : Nat} (SY : Strategy d j) (a : Fin d) (p : Pair d j) : Bool :=
  (List.finRange j).any fun t =>
    SY p.2 t (hist p.1 t) a && decide (p.1 a = t)

theorem exists_of_hitXLabel_eq_true {d j : Nat} {SX : Strategy d j} {b : Fin d}
    {p : Pair d j} (h : hitXLabel SX b p = true) :
    ∃ t : Fin j, SX p.1 t (hist p.2 t) b = true ∧ p.2 b = t := by
  unfold hitXLabel at h
  rw [List.any_eq_true] at h
  rcases h with ⟨t, _, ht⟩
  rw [Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ⟨t, ht.1, ht.2⟩

theorem exists_of_hitYLabel_eq_true {d j : Nat} {SY : Strategy d j} {a : Fin d}
    {p : Pair d j} (h : hitYLabel SY a p = true) :
    ∃ t : Fin j, SY p.2 t (hist p.1 t) a = true ∧ p.1 a = t := by
  unfold hitYLabel at h
  rw [List.any_eq_true] at h
  rcases h with ⟨t, _, ht⟩
  rw [Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ⟨t, ht.1, ht.2⟩

theorem hitXLabel_eq_true_of {d j : Nat} {SX : Strategy d j} {b : Fin d}
    {p : Pair d j} {t : Fin j}
    (h : SX p.1 t (hist p.2 t) b = true) (hy : p.2 b = t) :
    hitXLabel SX b p = true := by
  unfold hitXLabel
  rw [List.any_eq_true]
  refine ⟨t, List.mem_finRange t, ?_⟩
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h, hy⟩

theorem hitYLabel_eq_true_of {d j : Nat} {SY : Strategy d j} {a : Fin d}
    {p : Pair d j} {t : Fin j}
    (h : SY p.2 t (hist p.1 t) a = true) (hx : p.1 a = t) :
    hitYLabel SY a p = true := by
  unfold hitYLabel
  rw [List.any_eq_true]
  refine ⟨t, List.mem_finRange t, ?_⟩
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h, hx⟩

def fiberKeyX {d j : Nat} (b : Fin d) (p : Pair d j) : Vec (d + (d - 1)) j :=
  concatVec p.1 (deleteCoord b p.2)

def fiberKeyY {d j : Nat} (a : Fin d) (p : Pair d j) : Vec ((d - 1) + d) j :=
  concatVec (deleteCoord a p.1) p.2

theorem fiberKeyX_inj_on_hits {d j : Nat} (SX : Strategy d j) (hvalid : Valid SX)
    (b : Fin d) {p q : Pair d j}
    (hp : hitXLabel SX b p = true) (hq : hitXLabel SX b q = true)
    (hkey : fiberKeyX b p = fiberKeyX b q) : p = q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨x', y'⟩
  unfold fiberKeyX at hkey
  have hx : x = x' := concatVec_left_inj hkey
  have hdel : deleteCoord b y = deleteCoord b y' := concatVec_right_inj hkey
  have hagree := deleteCoord_eq_of_eq b y y' hdel
  rcases exists_of_hitXLabel_eq_true hp with ⟨t, ht, hyt⟩
  rcases exists_of_hitXLabel_eq_true hq with ⟨t', ht', hy't'⟩
  simp only at ht hyt ht' hy't'
  have hyupd : upd y b t = y := by
    rw [← hyt]
    exact upd_own y b
  have hy'upd : y' = upd y b t' := by
    have h0 := upd_eq_of_agree (y := y) (y' := y') b hagree
    rw [hy't'] at h0
    exact h0
  have ht1 : SX x t (hist (upd y b t) t) b = true := by
    rw [hyupd]
    exact ht
  have ht2 : SX x t' (hist (upd y b t') t') b = true := by
    rw [hx, ← hy'upd]
    exact ht'
  have hts : t = t' :=
    adaptive_game_single_label_hit_bound SX hvalid x b y t t' ht1 ht2
  have hyy' : y = y' := by
    rw [hy'upd]
    rw [← hts]
    exact hyupd.symm
  exact Prod.ext hx hyy'

theorem fiberKeyY_inj_on_hits {d j : Nat} (SY : Strategy d j) (hvalid : Valid SY)
    (a : Fin d) {p q : Pair d j}
    (hp : hitYLabel SY a p = true) (hq : hitYLabel SY a q = true)
    (hkey : fiberKeyY a p = fiberKeyY a q) : p = q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨x', y'⟩
  unfold fiberKeyY at hkey
  have hdel : deleteCoord a x = deleteCoord a x' := concatVec_left_inj hkey
  have hy : y = y' := concatVec_right_inj hkey
  have hagree := deleteCoord_eq_of_eq a x x' hdel
  rcases exists_of_hitYLabel_eq_true hp with ⟨t, ht, hxt⟩
  rcases exists_of_hitYLabel_eq_true hq with ⟨t', ht', hx't'⟩
  simp only at ht hxt ht' hx't'
  have hxupd : upd x a t = x := by
    rw [← hxt]
    exact upd_own x a
  have hx'upd : x' = upd x a t' := by
    have h0 := upd_eq_of_agree (y := x) (y' := x') a hagree
    rw [hx't'] at h0
    exact h0
  have ht1 : SY y t (hist (upd x a t) t) a = true := by
    rw [hxupd]
    exact ht
  have ht2 : SY y t' (hist (upd x a t') t') a = true := by
    rw [hy, ← hx'upd]
    exact ht'
  have hts : t = t' :=
    adaptive_game_single_label_hit_bound SY hvalid y a x t t' ht1 ht2
  have hxx' : x = x' := by
    rw [hx'upd]
    rw [← hts]
    exact hxupd.symm
  exact Prod.ext hxx' hy

theorem countP_hitXLabel_le {d j : Nat} (hd : 1 ≤ d)
    (SX : Strategy d j) (hvalid : Valid SX) (b : Fin d) :
    List.countP (hitXLabel SX b) (enumPairs d j) ≤ j ^ (d + (d - 1)) := by
  classical
  let L := (enumPairs d j).filter (hitXLabel SX b)
  have hcount : List.countP (hitXLabel SX b) (enumPairs d j) = L.length := by
    unfold L
    exact List.countP_eq_length_filter
  rw [hcount]
  let f := fiberKeyX (j := j) b
  let M := L.map f
  have hMlen : M.length = L.length := List.length_map f
  rw [← hMlen]
  have hLnod : L.Nodup := by
    unfold L
    exact nodup_filter _ (enumPairs_nodup d j)
  have hMinj : ∀ p, p ∈ L → ∀ q, q ∈ L → f p = f q → p = q := by
    intro p hp q hq hpq
    have hp' : hitXLabel SX b p = true := (List.mem_filter.mp hp).2
    have hq' : hitXLabel SX b q = true := (List.mem_filter.mp hq).2
    exact fiberKeyX_inj_on_hits SX hvalid b hp' hq' hpq
  have hMnod : M.Nodup := nodup_map_of_inj_on f hLnod hMinj
  have hMsub : ∀ z, z ∈ M → z ∈ enumVec (d + (d - 1)) j := by
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨p, _, rfl⟩
    exact enumVec_complete (d + (d - 1)) j (f p)
  have hle := nodup_subset_length hMnod hMsub
  rwa [enumVec_length] at hle

theorem countP_hitYLabel_le {d j : Nat} (hd : 1 ≤ d)
    (SY : Strategy d j) (hvalid : Valid SY) (a : Fin d) :
    List.countP (hitYLabel SY a) (enumPairs d j) ≤ j ^ (d + (d - 1)) := by
  classical
  let L := (enumPairs d j).filter (hitYLabel SY a)
  have hcount : List.countP (hitYLabel SY a) (enumPairs d j) = L.length := by
    unfold L
    exact List.countP_eq_length_filter
  rw [hcount]
  let f := fiberKeyY (j := j) a
  let M := L.map f
  have hMlen : M.length = L.length := List.length_map f
  rw [← hMlen]
  have hLnod : L.Nodup := by
    unfold L
    exact nodup_filter _ (enumPairs_nodup d j)
  have hMinj : ∀ p, p ∈ L → ∀ q, q ∈ L → f p = f q → p = q := by
    intro p hp q hq hpq
    have hp' : hitYLabel SY a p = true := (List.mem_filter.mp hp).2
    have hq' : hitYLabel SY a q = true := (List.mem_filter.mp hq).2
    exact fiberKeyY_inj_on_hits SY hvalid a hp' hq' hpq
  have hMnod : M.Nodup := nodup_map_of_inj_on f hLnod hMinj
  have hMsub : ∀ z, z ∈ M → z ∈ enumVec ((d - 1) + d) j := by
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨p, _, rfl⟩
    exact enumVec_complete ((d - 1) + d) j (f p)
  have hle := nodup_subset_length hMnod hMsub
  rw [enumVec_length] at hle
  have hexp : (d - 1) + d = d + (d - 1) := by omega
  have hpow : j ^ ((d - 1) + d) = j ^ (d + (d - 1)) := by rw [hexp]
  exact Nat.le_trans hle (Nat.le_of_eq hpow)

-- ---------------------------------------------------------------------------
-- Union bound over the 2d labels and conclusion j <= 2 d
-- ---------------------------------------------------------------------------

def HitX {d j : Nat} (SX : Strategy d j) (x y : Vec d j) : Prop :=
  ∃ (b : Fin d) (t : Fin j), SX x t (hist y t) b = true ∧ y b = t

def HitY {d j : Nat} (SY : Strategy d j) (y x : Vec d j) : Prop :=
  ∃ (a : Fin d) (t : Fin j), SY y t (hist x t) a = true ∧ x a = t

def hitPreds {d j : Nat} (SX SY : Strategy d j) : List (Pair d j → Bool) :=
  (List.finRange d).map (hitXLabel SX) ++ (List.finRange d).map (hitYLabel SY)

def winPred {d j : Nat} (SX SY : Strategy d j) (p : Pair d j) : Bool :=
  (hitPreds SX SY).any fun P => P p

theorem mem_hitPreds_X {d j : Nat} (SX SY : Strategy d j) (b : Fin d) :
    hitXLabel SX b ∈ hitPreds SX SY := by
  unfold hitPreds
  rw [List.mem_append]
  exact Or.inl (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)

theorem mem_hitPreds_Y {d j : Nat} (SX SY : Strategy d j) (a : Fin d) :
    hitYLabel SY a ∈ hitPreds SX SY := by
  unfold hitPreds
  rw [List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)

theorem winPred_eq_true_of_HitX {d j : Nat} (SX SY : Strategy d j)
    {x y : Vec d j} (h : HitX SX x y) : winPred SX SY (x, y) = true := by
  rcases h with ⟨b, t, ht, hy⟩
  unfold winPred
  rw [List.any_eq_true]
  refine ⟨hitXLabel SX b, mem_hitPreds_X SX SY b, ?_⟩
  exact hitXLabel_eq_true_of (p := (x, y)) ht hy

theorem winPred_eq_true_of_HitY {d j : Nat} (SX SY : Strategy d j)
    {x y : Vec d j} (h : HitY SY y x) : winPred SX SY (x, y) = true := by
  rcases h with ⟨a, t, ht, hx⟩
  unfold winPred
  rw [List.any_eq_true]
  refine ⟨hitYLabel SY a, mem_hitPreds_Y SX SY a, ?_⟩
  exact hitYLabel_eq_true_of (p := (x, y)) ht hx

theorem countP_le_B_of_mem_hitPreds {d j : Nat} (hd : 1 ≤ d)
    (SX SY : Strategy d j) (hX : Valid SX) (hY : Valid SY)
    (P : Pair d j → Bool) (hP : P ∈ hitPreds SX SY) :
    List.countP P (enumPairs d j) ≤ j ^ (d + (d - 1)) := by
  unfold hitPreds at hP
  rw [List.mem_append] at hP
  rcases hP with hPX | hPY
  · rw [List.mem_map] at hPX
    rcases hPX with ⟨b, _, rfl⟩
    exact countP_hitXLabel_le hd SX hX b
  · rw [List.mem_map] at hPY
    rcases hPY with ⟨a, _, rfl⟩
    exact countP_hitYLabel_le hd SY hY a

theorem adaptive_game_lower_bound {d j : Nat} (hj : 0 < j)
    (SX SY : Strategy d j) (hX : Valid SX) (hY : Valid SY)
    (hwin : ∀ x y : Vec d j, HitX SX x y ∨ HitY SY y x) :
    j ≤ 2 * d := by
  by_cases hd0 : d = 0
  · subst d
    have hw := hwin (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    rcases hw with ⟨b, t, _⟩ | ⟨a, t, _⟩
    · exact Fin.elim0 b
    · exact Fin.elim0 a
  · have hd : 1 ≤ d := by omega
    let preds := hitPreds SX SY
    have hlenpreds : preds.length = 2 * d := by
      unfold preds hitPreds
      simp [List.length_append, List.length_map, List.length_finRange]
      omega
    have hall : ∀ p, p ∈ enumPairs d j → winPred SX SY p = true := by
      intro p _
      rcases p with ⟨x, y⟩
      rcases hwin x y with hx | hy
      · exact winPred_eq_true_of_HitX SX SY hx
      · exact winPred_eq_true_of_HitY SX SY hy
    have hcount_any :
        List.countP (fun p => preds.any (fun P => P p)) (enumPairs d j) =
          (enumPairs d j).length := by
      apply countP_eq_length_of_all
      intro p hp
      exact hall p hp
    have hunion := countP_any_le_sum preds (enumPairs d j)
    have hsum_le :
        (preds.map (fun P => List.countP P (enumPairs d j))).sum ≤
          preds.length * j ^ (d + (d - 1)) := by
      apply sum_le_length_mul
      intro P hP
      exact countP_le_B_of_mem_hitPreds hd SX SY hX hY P hP
    have hle : j ^ (d + d) ≤ (2 * d) * j ^ (d + (d - 1)) := by
      have hlenpairs := enumPairs_length d j
      calc
        j ^ (d + d) = (enumPairs d j).length := hlenpairs.symm
        _ = List.countP (fun p => preds.any (fun P => P p)) (enumPairs d j) :=
            hcount_any.symm
        _ ≤ (preds.map (fun P => List.countP P (enumPairs d j))).sum := hunion
        _ ≤ preds.length * j ^ (d + (d - 1)) := hsum_le
        _ = (2 * d) * j ^ (d + (d - 1)) := by rw [hlenpreds]
    have hexp : d + d = (d + (d - 1)) + 1 := by omega
    have hp_pos : 0 < j ^ (d + (d - 1)) := Nat.pow_pos (a := j) hj
    have hpow : j ^ (d + d) = j ^ (d + (d - 1)) * j := by
      rw [hexp, Nat.pow_succ]
    have hle' :
        j ^ (d + (d - 1)) * j ≤ j ^ (d + (d - 1)) * (2 * d) := by
      rw [← hpow]
      have hcomm : (2 * d) * j ^ (d + (d - 1)) =
          j ^ (d + (d - 1)) * (2 * d) := Nat.mul_comm _ _
      rw [← hcomm]
      exact hle
    exact Nat.le_of_mul_le_mul_left hle' hp_pos

end AdaptiveGame

-- ---------------------------------------------------------------------------
-- Boolean finite sets on Fin K and sphere-packing disjointness
-- ---------------------------------------------------------------------------

section SpherePacking

def cardBool {K : Nat} (S : Fin K → Bool) : Nat :=
  List.countP S (List.finRange K)

def setDiff {K : Nat} (S T : Fin K → Bool) : Fin K → Bool :=
  fun i => S i && !T i

def setAnd {K : Nat} (S T : Fin K → Bool) : Fin K → Bool :=
  fun i => S i && T i

def setUnion {K : Nat} (S T : Fin K → Bool) : Fin K → Bool :=
  fun i => S i || T i

theorem countP_le_of_imp {α : Type u} (p q : α → Bool) :
    ∀ (l : List α), (∀ a, a ∈ l → p a = true → q a = true) →
      List.countP p l ≤ List.countP q l
  | [], _ => by simp
  | a :: t, h => by
      rw [List.countP_cons, List.countP_cons]
      have ha : p a = true → q a = true := h a (by simp)
      have ht : ∀ b, b ∈ t → p b = true → q b = true :=
        fun b hb => h b (by simp [hb])
      have ih := countP_le_of_imp p q t ht
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq] at * <;> omega

theorem countP_partition {α : Type u} (p q : α → Bool) :
    ∀ (l : List α),
      List.countP p l =
        List.countP (fun a => p a && q a) l +
          List.countP (fun a => p a && !q a) l
  | [] => by simp
  | a :: t => by
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      have ih := countP_partition p q t
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

theorem countP_inclusion_exclusion {α : Type u} (p q : α → Bool) :
    ∀ (l : List α),
      List.countP (fun a => p a || q a) l +
          List.countP (fun a => p a && q a) l =
        List.countP p l + List.countP q l
  | [] => by simp
  | a :: t => by
      rw [List.countP_cons, List.countP_cons, List.countP_cons, List.countP_cons]
      have ih := countP_inclusion_exclusion p q t
      cases hp : p a <;> cases q a <;> simp [hp] <;> omega

theorem cardBool_congr {K : Nat} {S T : Fin K → Bool}
    (h : ∀ i, S i = T i) : cardBool S = cardBool T := by
  unfold cardBool
  apply List.countP_congr
  intro i _
  rw [h i]

theorem cardBool_partition {K : Nat} (S U : Fin K → Bool) :
    cardBool S = cardBool (setAnd S U) + cardBool (setDiff S U) := by
  unfold cardBool setAnd setDiff
  exact countP_partition S U (List.finRange K)

theorem cardBool_le_of_imp {K : Nat} {S U : Fin K → Bool}
    (h : ∀ i, S i = true → U i = true) : cardBool S ≤ cardBool U := by
  unfold cardBool
  apply countP_le_of_imp
  intro i _ hi
  exact h i hi

theorem cardBool_inclusion_exclusion {K : Nat} (S U : Fin K → Bool) :
    cardBool (setUnion S U) + cardBool (setAnd S U) =
      cardBool S + cardBool U := by
  unfold cardBool setUnion setAnd
  exact countP_inclusion_exclusion S U (List.finRange K)

theorem sphere_packing_balls_disjoint {K t d r : Nat}
    (S T U : Fin K → Bool)
    (hS : cardBool S = t) (hT : cardBool T = t) (hU : cardBool U = t)
    (hST : d ≤ cardBool (setDiff S T))
    (h2r : 2 * r < d) :
    ¬ (cardBool (setDiff S U) ≤ r ∧ cardBool (setDiff T U) ≤ r) := by
  intro h
  rcases h with ⟨hSU, hTU⟩
  let P : Fin K → Bool := setAnd S U
  let Q : Fin K → Bool := setAnd T U
  -- partitions of S and T by U
  have hpartS : t = cardBool P + cardBool (setDiff S U) := by
    rw [← hS]
    exact cardBool_partition S U
  have hpartT : t = cardBool Q + cardBool (setDiff T U) := by
    rw [← hT]
    exact cardBool_partition T U
  -- union of P and Q lies inside U
  have hunionU : cardBool (setUnion P Q) ≤ t := by
    rw [← hU]
    apply cardBool_le_of_imp
    intro i hi
    simp [setUnion, P, Q, setAnd] at hi
    rcases hi with hpq | hpq
    · exact hpq.2
    · exact hpq.2
  -- inclusion-exclusion for P and Q
  have hIE := cardBool_inclusion_exclusion P Q
  -- intersection P ∩ Q = S ∩ T ∩ U, contained in S ∩ T
  have hinter_le : cardBool (setAnd P Q) ≤ cardBool (setAnd S T) := by
    apply cardBool_le_of_imp
    intro i hi
    simp [setAnd, P, Q] at hi ⊢
    exact ⟨hi.1.1, hi.2.1⟩
  have hIE' : cardBool (setAnd P Q) + cardBool (setUnion P Q) =
      cardBool P + cardBool Q := by
    rw [Nat.add_comm]
    exact hIE
  -- combine: cardBool (S ∩ T) + 2 r >= t
  have hge : t ≤ cardBool (setAnd P Q) + 2 * r := by
    omega
  have hge2 : t ≤ cardBool (setAnd S T) + 2 * r := by
    omega
  -- partition of S by T gives cardBool(S \ T) <= 2r
  have hpartST := cardBool_partition S T
  have hdiff_le : cardBool (setDiff S T) ≤ 2 * r := by
    omega
  omega

-- ---------------------------------------------------------------------------
-- Shift graph is triangle-free
-- ---------------------------------------------------------------------------

def ShiftEdge {V α : Type u} (lt : V → V → Prop) (x f : V → α) (u v : V) : Prop :=
  lt u v ∧ x u = f v

theorem shift_graph_triangle_free {V α : Type u} (lt : V → V → Prop)
    (hirr : ∀ v, ¬ lt v v)
    (htrans : ∀ {u v w : V}, lt u v → lt v w → lt u w)
    (x f : V → α) (hne : ∀ v, f v ≠ x v) :
    ¬ ∃ u v w : V,
      lt u v ∧ lt v w ∧
        ShiftEdge lt x f u v ∧ ShiftEdge lt x f v w ∧ ShiftEdge lt x f u w := by
  rintro ⟨u, v, w, huv, hvw, h1, h2, h3⟩
  rcases h1 with ⟨_, hxufv⟩
  rcases h2 with ⟨_, hxvfw⟩
  rcases h3 with ⟨_, hxufw⟩
  have hfvfw : f v = f w := hxufv.symm.trans hxufw
  have hxvfv : x v = f v := hxvfw.trans hfvfw.symm
  exact hne v hxvfv.symm

end SpherePacking

end BarrierTheorems

#print axioms BarrierTheorems.shift_graph_triangle_free
#print axioms BarrierTheorems.adaptive_game_single_label_hit_bound
#print axioms BarrierTheorems.adaptive_game_lower_bound
#print axioms BarrierTheorems.sphere_packing_balls_disjoint
