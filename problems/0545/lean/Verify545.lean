import Init
set_option linter.unusedVariables false

def IsRedClique {N : Nat} (C : Fin N -> Fin N -> Bool) (l : List (Fin N)) : Prop :=
  l.Nodup ∧ ∀ u ∈ l, ∀ v ∈ l, u ≠ v -> C u v = true

def IsBlueClique {N : Nat} (C : Fin N -> Fin N -> Bool) (l : List (Fin N)) : Prop :=
  l.Nodup ∧ ∀ u ∈ l, ∀ v ∈ l, u ≠ v -> C u v = false

def Avoids (a b N : Nat) : Prop :=
  ∃ C : Fin N -> Fin N -> Bool,
    (∀ u v, C u v = C v u) ∧
    (∀ l, IsRedClique C l -> l.length < a) ∧
    (∀ l, IsBlueClique C l -> l.length < b)

def mergeColor (M1 M2 : Nat) (C1 : Fin M1 -> Fin M1 -> Bool)
    (C2 : Fin M2 -> Fin M2 -> Bool) (u v : Fin (M1 + M2)) : Bool :=
  if hu : u.val < M1 then
    if hv : v.val < M1 then
      C1 ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else false
  else
    if hv : v.val < M1 then false
    else C2 ⟨u.val - M1, by omega⟩ ⟨v.val - M1, by omega⟩

theorem mergeColor_symm (M1 M2 : Nat) (C1 : Fin M1 -> Fin M1 -> Bool)
    (C2 : Fin M2 -> Fin M2 -> Bool)
    (h1 : ∀ u v, C1 u v = C1 v u) (h2 : ∀ u v, C2 u v = C2 v u) :
    ∀ u v : Fin (M1 + M2), mergeColor M1 M2 C1 C2 u v = mergeColor M1 M2 C1 C2 v u := by
  intro u v
  by_cases hu : u.val < M1
  · by_cases hv : v.val < M1
    · simpa [mergeColor, hu, hv] using h1 ⟨u.val, hu⟩ ⟨v.val, hv⟩
    · simp [mergeColor, hu, hv]
  · by_cases hv : v.val < M1
    · simp [mergeColor, hu, hv]
    · simpa [mergeColor, hu, hv] using h2 ⟨u.val - M1, by omega⟩ ⟨v.val - M1, by omega⟩

theorem merge_left_left (M1 M2 : Nat) (C1 : Fin M1 -> Fin M1 -> Bool)
    (C2 : Fin M2 -> Fin M2 -> Bool) (u v : Fin (M1 + M2))
    (hu : u.val < M1) (hv : v.val < M1) :
    mergeColor M1 M2 C1 C2 u v = C1 ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
  simp [mergeColor, hu, hv]

theorem merge_left_right (M1 M2 : Nat) (C1 : Fin M1 -> Fin M1 -> Bool)
    (C2 : Fin M2 -> Fin M2 -> Bool) (u v : Fin (M1 + M2))
    (hu : u.val < M1) (hv : ¬ v.val < M1) :
    mergeColor M1 M2 C1 C2 u v = false := by
  simp [mergeColor, hu, hv]

theorem merge_right_left (M1 M2 : Nat) (C1 : Fin M1 -> Fin M1 -> Bool)
    (C2 : Fin M2 -> Fin M2 -> Bool) (u v : Fin (M1 + M2))
    (hu : ¬ u.val < M1) (hv : v.val < M1) :
    mergeColor M1 M2 C1 C2 u v = false := by
  simp [mergeColor, hu, hv]

theorem merge_right_right (M1 M2 : Nat) (C1 : Fin M1 -> Fin M1 -> Bool)
    (C2 : Fin M2 -> Fin M2 -> Bool) (u v : Fin (M1 + M2))
    (hu : ¬ u.val < M1) (hv : ¬ v.val < M1) :
    mergeColor M1 M2 C1 C2 u v =
      C2 ⟨u.val - M1, by omega⟩ ⟨v.val - M1, by omega⟩ := by
  simp [mergeColor, hu, hv]

def liftLeft {M1 M2 : Nat} (l : List (Fin (M1 + M2)))
    (h : ∀ v ∈ l, v.val < M1) : List (Fin M1) :=
  match l with
  | [] => []
  | v :: vs => ⟨v.val, h v (by simp)⟩ :: liftLeft vs (fun w hw => h w (by simp [hw]))

def liftRight {M1 M2 : Nat} (l : List (Fin (M1 + M2)))
    (h : ∀ v ∈ l, ¬ v.val < M1) : List (Fin M2) :=
  match l with
  | [] => []
  | v :: vs =>
      ⟨v.val - M1, by have hv := h v (by simp); have hl := v.isLt; omega⟩ ::
        liftRight vs (fun w hw => h w (by simp [hw]))

theorem mem_liftLeft {M1 M2 : Nat} : ∀ (l : List (Fin (M1 + M2)))
    (h : ∀ v ∈ l, v.val < M1) (w : Fin M1),
    w ∈ liftLeft l h -> ∃ v ∈ l, v.val = w.val := by
  intro l
  induction l with
  | nil =>
      intro h w hw
      simp [liftLeft] at hw
  | cons v vs ih =>
      intro h w hw
      simp only [liftLeft, List.mem_cons] at hw
      rcases hw with hhead | htail
      · refine ⟨v, by simp, ?_⟩
        rw [hhead]
      · obtain ⟨z, hz, hval⟩ := ih (fun w' hw' => h w' (by simp [hw'])) w htail
        exact ⟨z, by simp [hz], hval⟩

theorem mem_liftRight {M1 M2 : Nat} : ∀ (l : List (Fin (M1 + M2)))
    (h : ∀ v ∈ l, ¬ v.val < M1) (w : Fin M2),
    w ∈ liftRight l h -> ∃ v ∈ l, v.val = w.val + M1 := by
  intro l
  induction l with
  | nil =>
      intro h w hw
      simp [liftRight] at hw
  | cons v vs ih =>
      intro h w hw
      simp only [liftRight, List.mem_cons] at hw
      rcases hw with hhead | htail
      · refine ⟨v, by simp, ?_⟩
        have hvn : ¬ v.val < M1 := h v (by simp)
        have hwv : w.val = v.val - M1 := by rw [hhead]
        omega
      · obtain ⟨z, hz, hval⟩ := ih (fun w' hw' => h w' (by simp [hw'])) w htail
        exact ⟨z, by simp [hz], hval⟩

theorem liftLeft_length {M1 M2 : Nat} : ∀ (l : List (Fin (M1 + M2)))
    (h : ∀ v ∈ l, v.val < M1), (liftLeft l h).length = l.length := by
  intro l
  induction l with
  | nil => intro h; simp [liftLeft]
  | cons v vs ih =>
      intro h
      simp [liftLeft, ih]

theorem liftRight_length {M1 M2 : Nat} : ∀ (l : List (Fin (M1 + M2)))
    (h : ∀ v ∈ l, ¬ v.val < M1), (liftRight l h).length = l.length := by
  intro l
  induction l with
  | nil => intro h; simp [liftRight]
  | cons v vs ih =>
      intro h
      simp [liftRight, ih]

theorem liftLeft_nodup {M1 M2 : Nat} : ∀ (l : List (Fin (M1 + M2)))
    (h : ∀ v ∈ l, v.val < M1), l.Nodup -> (liftLeft l h).Nodup := by
  intro l
  induction l with
  | nil =>
      intro h hn
      simp [liftLeft]
  | cons v vs ih =>
      intro h hn
      rw [List.nodup_cons] at hn
      have hstep : liftLeft (v :: vs) h =
          ⟨v.val, h v (by simp)⟩ :: liftLeft vs (fun w hw => h w (by simp [hw])) := rfl
      rw [hstep, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨z, hz, hval⟩ := mem_liftLeft vs _ _ hmem
        apply hn.1
        have hz_eq : z = v := Fin.ext hval
        rw [hz_eq] at hz
        exact hz
      · exact ih (fun w hw => h w (by simp [hw])) hn.2

theorem liftRight_nodup {M1 M2 : Nat} : ∀ (l : List (Fin (M1 + M2)))
    (h : ∀ v ∈ l, ¬ v.val < M1), l.Nodup -> (liftRight l h).Nodup := by
  intro l
  induction l with
  | nil =>
      intro h hn
      simp [liftRight]
  | cons v vs ih =>
      intro h hn
      rw [List.nodup_cons] at hn
      have hstep : liftRight (v :: vs) h =
          ⟨v.val - M1, by have hv := h v (by simp); have hl := v.isLt; omega⟩ ::
            liftRight vs (fun w hw => h w (by simp [hw])) := rfl
      rw [hstep, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨z, hz, hval⟩ := mem_liftRight vs _ _ hmem
        apply hn.1
        have hv : ¬ v.val < M1 := h v (by simp)
        have hval' : z.val = (v.val - M1) + M1 := by exact hval
        have hz_eq : z = v := by
          apply Fin.ext
          omega
        rw [hz_eq] at hz
        exact hz
      · exact ih (fun w hw => h w (by simp [hw])) hn.2

theorem liftLeft_isRed {M1 M2 : Nat} (C1 : Fin M1 -> Fin M1 -> Bool)
    (C2 : Fin M2 -> Fin M2 -> Bool) (l : List (Fin (M1 + M2)))
    (hleft : ∀ v ∈ l, v.val < M1)
    (hl : IsRedClique (mergeColor M1 M2 C1 C2) l) :
    IsRedClique C1 (liftLeft l hleft) := by
  constructor
  · exact liftLeft_nodup l hleft hl.1
  · intro u hu v hv huv
    obtain ⟨u0, hu0, huval⟩ := mem_liftLeft l hleft u hu
    obtain ⟨v0, hv0, hvval⟩ := mem_liftLeft l hleft v hv
    have hne : u0 ≠ v0 := by
      intro heq
      apply huv
      apply Fin.ext
      rw [← huval, ← hvval, heq]
    have hred := hl.2 u0 hu0 v0 hv0 hne
    have huL := hleft u0 hu0
    have hvL := hleft v0 hv0
    rw [merge_left_left M1 M2 C1 C2 u0 v0 huL hvL] at hred
    have hu_eq : (⟨u0.val, huL⟩ : Fin M1) = u := Fin.ext huval
    have hv_eq : (⟨v0.val, hvL⟩ : Fin M1) = v := Fin.ext hvval
    rw [hu_eq, hv_eq] at hred
    exact hred

theorem liftLeft_isBlue {M1 M2 : Nat} (C1 : Fin M1 -> Fin M1 -> Bool)
    (C2 : Fin M2 -> Fin M2 -> Bool) (l : List (Fin (M1 + M2)))
    (hleft : ∀ v ∈ l, v.val < M1)
    (hl : IsBlueClique (mergeColor M1 M2 C1 C2) l) :
    IsBlueClique C1 (liftLeft l hleft) := by
  constructor
  · exact liftLeft_nodup l hleft hl.1
  · intro u hu v hv huv
    obtain ⟨u0, hu0, huval⟩ := mem_liftLeft l hleft u hu
    obtain ⟨v0, hv0, hvval⟩ := mem_liftLeft l hleft v hv
    have hne : u0 ≠ v0 := by
      intro heq
      apply huv
      apply Fin.ext
      rw [← huval, ← hvval, heq]
    have hblue := hl.2 u0 hu0 v0 hv0 hne
    have huL := hleft u0 hu0
    have hvL := hleft v0 hv0
    rw [merge_left_left M1 M2 C1 C2 u0 v0 huL hvL] at hblue
    have hu_eq : (⟨u0.val, huL⟩ : Fin M1) = u := Fin.ext huval
    have hv_eq : (⟨v0.val, hvL⟩ : Fin M1) = v := Fin.ext hvval
    rw [hu_eq, hv_eq] at hblue
    exact hblue

theorem liftRight_isRed {M1 M2 : Nat} (C1 : Fin M1 -> Fin M1 -> Bool)
    (C2 : Fin M2 -> Fin M2 -> Bool) (l : List (Fin (M1 + M2)))
    (hright : ∀ v ∈ l, ¬ v.val < M1)
    (hl : IsRedClique (mergeColor M1 M2 C1 C2) l) :
    IsRedClique C2 (liftRight l hright) := by
  constructor
  · exact liftRight_nodup l hright hl.1
  · intro u hu v hv huv
    obtain ⟨u0, hu0, huval⟩ := mem_liftRight l hright u hu
    obtain ⟨v0, hv0, hvval⟩ := mem_liftRight l hright v hv
    have hne : u0 ≠ v0 := by
      intro heq
      apply huv
      apply Fin.ext
      omega
    have hred := hl.2 u0 hu0 v0 hv0 hne
    have huR := hright u0 hu0
    have hvR := hright v0 hv0
    rw [merge_right_right M1 M2 C1 C2 u0 v0 huR hvR] at hred
    have hu_eq : (⟨u0.val - M1, by omega⟩ : Fin M2) = u := by
      apply Fin.ext
      show u0.val - M1 = u.val
      omega
    have hv_eq : (⟨v0.val - M1, by omega⟩ : Fin M2) = v := by
      apply Fin.ext
      show v0.val - M1 = v.val
      omega
    rw [hu_eq, hv_eq] at hred
    exact hred

theorem liftRight_isBlue {M1 M2 : Nat} (C1 : Fin M1 -> Fin M1 -> Bool)
    (C2 : Fin M2 -> Fin M2 -> Bool) (l : List (Fin (M1 + M2)))
    (hright : ∀ v ∈ l, ¬ v.val < M1)
    (hl : IsBlueClique (mergeColor M1 M2 C1 C2) l) :
    IsBlueClique C2 (liftRight l hright) := by
  constructor
  · exact liftRight_nodup l hright hl.1
  · intro u hu v hv huv
    obtain ⟨u0, hu0, huval⟩ := mem_liftRight l hright u hu
    obtain ⟨v0, hv0, hvval⟩ := mem_liftRight l hright v hv
    have hne : u0 ≠ v0 := by
      intro heq
      apply huv
      apply Fin.ext
      omega
    have hblue := hl.2 u0 hu0 v0 hv0 hne
    have huR := hright u0 hu0
    have hvR := hright v0 hv0
    rw [merge_right_right M1 M2 C1 C2 u0 v0 huR hvR] at hblue
    have hu_eq : (⟨u0.val - M1, by omega⟩ : Fin M2) = u := by
      apply Fin.ext
      show u0.val - M1 = u.val
      omega
    have hv_eq : (⟨v0.val - M1, by omega⟩ : Fin M2) = v := by
      apply Fin.ext
      show v0.val - M1 = v.val
      omega
    rw [hu_eq, hv_eq] at hblue
    exact hblue

theorem red_same_side (M1 M2 : Nat) (C1 : Fin M1 -> Fin M1 -> Bool)
    (C2 : Fin M2 -> Fin M2 -> Bool) (l : List (Fin (M1 + M2)))
    (hl : IsRedClique (mergeColor M1 M2 C1 C2) l) :
    (∀ v ∈ l, v.val < M1) ∨ (∀ v ∈ l, ¬ v.val < M1) := by
  cases l with
  | nil => left; intro v hv; simp at hv
  | cons v vs =>
      unfold IsRedClique at hl
      by_cases hv : v.val < M1
      · left
        intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hwt
        · exact hv
        · by_cases hwL : w.val < M1
          · exact hwL
          · exfalso
            have hne : v ≠ w := by
              intro h
              apply hwL
              rw [← h]
              exact hv
            have hred := hl.2 v (by simp) w (by simp [hwt]) hne
            rw [merge_left_right M1 M2 C1 C2 v w hv hwL] at hred
            exact Bool.false_ne_true hred
      · right
        intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hwt
        · exact hv
        · intro hwleft
          have hne : w ≠ v := by intro h; apply hv; rw [← h]; exact hwleft
          have hred := hl.2 w (by simp [hwt]) v (by simp) hne
          rw [merge_left_right M1 M2 C1 C2 w v hwleft hv] at hred
          exact Bool.false_ne_true hred

theorem filter_nodup {α : Type} (p : α -> Bool) : ∀ (l : List α),
    l.Nodup -> (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro hn; simp
  | cons a as ih =>
      intro hn
      rw [List.nodup_cons] at hn
      by_cases hp : p a = true
      · rw [List.filter_cons_of_pos hp, List.nodup_cons]
        constructor
        · intro hmem
          rw [List.mem_filter] at hmem
          exact hn.1 hmem.1
        · exact ih hn.2
      · rw [List.filter_cons_of_neg hp]
        exact ih hn.2

theorem filter_length_sum {α : Type} (p : α -> Bool) : ∀ (l : List α),
    (l.filter p).length + (l.filter (fun x => ! p x)).length = l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a as ih =>
      by_cases hp : p a = true
      · have hnp : ¬ (! p a) = true := by simp [hp]
        have h1 : (List.filter p (a :: as)).length = (List.filter p as).length + 1 := by
          rw [List.filter_cons_of_pos hp]; rfl
        have h2 : (List.filter (fun x => ! p x) (a :: as)).length =
            (List.filter (fun x => ! p x) as).length := by
          simp [List.filter, hp]
        rw [h1, h2, List.length_cons]
        have key := ih
        omega
      · have hp' : (! p a) = true := by
          cases h : p a <;> simp_all
        have h1 : (List.filter p (a :: as)).length = (List.filter p as).length := by
          simp [List.filter, hp]
        have h2 : (List.filter (fun x => ! p x) (a :: as)).length =
            (List.filter (fun x => ! p x) as).length + 1 := by
          simp [List.filter, hp']
        rw [h1, h2, List.length_cons]
        have key := ih
        omega

theorem ramsey_superadditivity (a b c M1 M2 : Nat)
    (h1 : Avoids a b M1) (h2 : Avoids a c M2) (hb : 1 <= b) (hc : 1 <= c) :
    Avoids a (b + c - 1) (M1 + M2) := by
  rcases h1 with ⟨C1, hsym1, hred1, hblue1⟩
  rcases h2 with ⟨C2, hsym2, hred2, hblue2⟩
  refine ⟨mergeColor M1 M2 C1 C2, mergeColor_symm M1 M2 C1 C2 hsym1 hsym2, ?_, ?_⟩
  · intro l hl
    rcases red_same_side M1 M2 C1 C2 l hl with hleft | hright
    · have hcl : IsRedClique C1 (liftLeft l hleft) := liftLeft_isRed C1 C2 l hleft hl
      have hlt := hred1 (liftLeft l hleft) hcl
      rw [liftLeft_length l hleft] at hlt
      exact hlt
    · have hcl : IsRedClique C2 (liftRight l hright) := liftRight_isRed C1 C2 l hright hl
      have hlt := hred2 (liftRight l hright) hcl
      rw [liftRight_length l hright] at hlt
      exact hlt
  · intro l hl
    let p : Fin (M1 + M2) -> Bool := fun u => decide (u.val < M1)
    let lL := l.filter p
    let lR := l.filter (fun x => ! p x)
    have hLall : ∀ v ∈ lL, v.val < M1 := by
      intro v hv
      rw [List.mem_filter] at hv
      exact decide_eq_true_eq.mp hv.2
    have hRall : ∀ v ∈ lR, ¬ v.val < M1 := by
      intro v hv
      rw [List.mem_filter] at hv
      have hpv : p v = false := by
        have hnot : (! p v) = true := hv.2
        cases h : p v <;> simp_all
      exact decide_eq_false_iff_not.mp hpv
    have hlLblue : IsBlueClique (mergeColor M1 M2 C1 C2) lL := by
      constructor
      · exact filter_nodup p l hl.1
      · intro u hu v hv huv
        rw [List.mem_filter] at hu hv
        exact hl.2 u hu.1 v hv.1 huv
    have hlRblue : IsBlueClique (mergeColor M1 M2 C1 C2) lR := by
      constructor
      · exact filter_nodup (fun x => ! p x) l hl.1
      · intro u hu v hv huv
        rw [List.mem_filter] at hu hv
        exact hl.2 u hu.1 v hv.1 huv
    have hLC1 : IsBlueClique C1 (liftLeft lL hLall) := liftLeft_isBlue C1 C2 lL hLall hlLblue
    have hltL := hblue1 (liftLeft lL hLall) hLC1
    rw [liftLeft_length lL hLall] at hltL
    have hRC2 : IsBlueClique C2 (liftRight lR hRall) := liftRight_isBlue C1 C2 lR hRall hlRblue
    have hltR := hblue2 (liftRight lR hRall) hRC2
    rw [liftRight_length lR hRall] at hltR
    have hsum : lL.length + lR.length = l.length := filter_length_sum p l
    omega

inductive GVertex (Z X0 L R : Type) : Type
| z : Z -> GVertex Z X0 L R
| x0 : X0 -> GVertex Z X0 L R
| l : L -> GVertex Z X0 L R
| r : R -> GVertex Z X0 L R

inductive GEdge {Z X0 L R : Type} :
    GVertex Z X0 L R -> GVertex Z X0 L R -> Prop
| zz {p q : Z} : p ≠ q -> GEdge (GVertex.z p) (GVertex.z q)
| zx {p : Z} {q : X0} : GEdge (GVertex.z p) (GVertex.x0 q)
| xz {p : Z} {q : X0} : GEdge (GVertex.x0 q) (GVertex.z p)
| xx {p q : X0} : p ≠ q -> GEdge (GVertex.x0 p) (GVertex.x0 q)
| zl {p : Z} {q : L} : GEdge (GVertex.z p) (GVertex.l q)
| lz {p : Z} {q : L} : GEdge (GVertex.l q) (GVertex.z p)
| lr {p : L} {q : R} : GEdge (GVertex.l p) (GVertex.r q)
| rl {p : L} {q : R} : GEdge (GVertex.r q) (GVertex.l p)

def claim22Map {Z X0 L R V : Type}
    (fX : Z ⊕ X0 -> V) (fL : L -> V) (fR : R -> V) :
    GVertex Z X0 L R -> V
  | GVertex.z a => fX (Sum.inl a)
  | GVertex.x0 a => fX (Sum.inr a)
  | GVertex.l a => fL a
  | GVertex.r a => fR a

theorem claim22_blue_embedding
    {Z X0 L R V : Type} (blue : V -> V -> Prop)
    (Xb L1 Bdiff Q : V -> Prop)
    (hXL : ∀ v, Xb v -> L1 v -> False)
    (hXB : ∀ v, Xb v -> Bdiff v -> False)
    (hLB : ∀ v, L1 v -> Bdiff v -> False)
    (hQsub : ∀ v, Q v -> Xb v)
    (hbsym : ∀ u v, blue u v -> blue v u)
    (hblueX : ∀ u v, Xb u -> Xb v -> u ≠ v -> blue u v)
    (hblueLQ : ∀ l q, L1 l -> Q q -> blue l q)
    (hblueLB : ∀ l b, L1 l -> Bdiff b -> blue l b)
    (fX : Z ⊕ X0 -> V) (fL : L -> V) (fR : R -> V)
    (hXb : ∀ x, Xb (fX x))
    (hZQ : ∀ z : Z, Q (fX (Sum.inl z)))
    (hL1img : ∀ l, L1 (fL l))
    (hBimg : ∀ r, Bdiff (fR r))
    (hXinj : Function.Injective fX)
    (hLinj : Function.Injective fL)
    (hRinj : Function.Injective fR) :
    ∃ f : GVertex Z X0 L R -> V,
      Function.Injective f ∧
      ∀ u v, GEdge u v -> blue (f u) (f v) := by
  refine ⟨claim22Map fX fL fR, ?_, ?_⟩
  · intro u v huv
    cases u <;> cases v <;> simp [claim22Map] at huv
    · have h := hXinj huv
      cases h
      rfl
    · exfalso
      have h := hXinj huv
      cases h
    · exfalso
      exact hXL (fX (Sum.inl _)) (hXb _) (by rw [huv]; exact hL1img _)
    · exfalso
      exact hXB (fX (Sum.inl _)) (hXb _) (by rw [huv]; exact hBimg _)
    · exfalso
      have h := hXinj huv
      cases h
    · have h := hXinj huv
      cases h
      rfl
    · exfalso
      exact hXL (fX (Sum.inr _)) (hXb _) (by rw [huv]; exact hL1img _)
    · exfalso
      exact hXB (fX (Sum.inr _)) (hXb _) (by rw [huv]; exact hBimg _)
    · exfalso
      exact hXL (fX (Sum.inl _)) (hXb _) (by rw [← huv]; exact hL1img _)
    · exfalso
      exact hXL (fX (Sum.inr _)) (hXb _) (by rw [← huv]; exact hL1img _)
    · have h := hLinj huv
      cases h
      rfl
    · exfalso
      exact hLB (fL _) (hL1img _) (by rw [huv]; exact hBimg _)
    · exfalso
      exact hXB (fX (Sum.inl _)) (hXb _) (by rw [← huv]; exact hBimg _)
    · exfalso
      exact hXB (fX (Sum.inr _)) (hXb _) (by rw [← huv]; exact hBimg _)
    · exfalso
      exact hLB (fL _) (hL1img _) (by rw [← huv]; exact hBimg _)
    · have h := hRinj huv
      cases h
      rfl
  · intro u v he
    cases he with
    | zz hne =>
        apply hblueX
        · exact hXb _
        · exact hXb _
        · intro h
          apply hne
          have h' := hXinj h
          cases h'
          rfl
    | zx =>
        apply hblueX
        · exact hXb _
        · exact hXb _
        · intro h
          have h' := hXinj h
          cases h'
    | xz =>
        apply hblueX
        · exact hXb _
        · exact hXb _
        · intro h
          have h' := hXinj h
          cases h'
    | xx hne =>
        apply hblueX
        · exact hXb _
        · exact hXb _
        · intro h
          apply hne
          have h' := hXinj h
          cases h'
          rfl
    | zl =>
        apply hbsym
        exact hblueLQ _ _ (hL1img _) (hZQ _)
    | lz =>
        exact hblueLQ _ _ (hL1img _) (hZQ _)
    | lr =>
        exact hblueLB _ _ (hL1img _) (hBimg _)
    | rl =>
        apply hbsym
        exact hblueLB _ _ (hL1img _) (hBimg _)

-- ---------------------------------------------------------------------------
-- Theorem 1 algebraic cores: Lemma 1.2 (Types 1, 2a, 2b) and k = n - 1
-- ---------------------------------------------------------------------------

theorem thm1_type2a_margin (n t p' m' : Nat)
    (_ht : 1 <= t) (hp : 2 <= p') (h : 2 * t + p' + 3 <= n) (hm : n - p' <= m') :
    2 * t + 3 <= m' ∧ p' + 2 <= n - 1 - 2 * t := by
  constructor <;> omega

theorem sq_margin (s : Nat) (hs : 5 <= s) :
    (s - 1) * (s - 3) < (s - 2) * (s + 1) := by
  have h1 : s + 1 = (s - 3) + 4 := by omega
  have h2 : s - 1 = (s - 2) + 1 := by omega
  rw [h1, h2, Nat.mul_add, Nat.add_mul]
  omega

theorem thm1_type2b_margin (n t p' : Nat) (ht : 1 <= t) (hp : 2 <= p')
    (h : 2 * t + p' + 3 <= n) :
    (n - p') * (n / 2) > (n - 1) + (n - p' - 1) * t := by
  let s := n - p'
  change s * (n / 2) > (n - 1) + (s - 1) * t
  have hs : 5 <= s := by omega
  have h2t : 2 * t <= s - 3 := by omega
  have hn : n = s + p' := by omega
  have hdiv : 2 * (n / 2) >= n - 1 := by omega
  have hA : s * (n - 1) <= 2 * (s * (n / 2)) := by
    calc
      s * (n - 1) <= s * (2 * (n / 2)) := Nat.mul_le_mul_left s hdiv
      _ = 2 * (s * (n / 2)) := by rw [Nat.mul_left_comm]
  have hB : 2 * ((s - 1) * t) <= (s - 1) * (s - 3) := by
    calc
      2 * ((s - 1) * t) = (s - 1) * (2 * t) := by rw [Nat.mul_left_comm, Nat.mul_comm 2 t]
      _ <= (s - 1) * (s - 3) := Nat.mul_le_mul_left (s - 1) h2t
  have hC : 2 * (n - 1 + (s - 1) * t) <= 2 * (n - 1) + (s - 1) * (s - 3) := by omega
  have hD : 2 * (n - 1) + (s - 1) * (s - 3) < s * (n - 1) := by
    have hsp : s + 1 <= n - 1 := by omega
    have h1 : (s - 1) * (s - 3) < (s - 2) * (s + 1) := sq_margin s hs
    have h2 : (s - 2) * (s + 1) <= (s - 2) * (n - 1) := Nat.mul_le_mul_left (s - 2) hsp
    have h3 : s * (n - 1) = 2 * (n - 1) + (s - 2) * (n - 1) := by
      calc
        s * (n - 1) = (2 + (s - 2)) * (n - 1) :=
          congrArg (fun x => x * (n - 1)) (show s = 2 + (s - 2) by omega)
        _ = 2 * (n - 1) + (s - 2) * (n - 1) := by rw [Nat.add_mul]
    omega
  omega

theorem final_core (n t : Nat) (hn : 7 <= n) (ht : 1 <= t) (h : 2 * t + 5 <= n) :
    2 * n * n + 6 > 6 * n + (n - 1) * (n + t) := by
  have hnt : n + t <= 2 * n - 5 := by omega
  have h1 : (n - 1) * (n + t) <= (n - 1) * (2 * n - 5) := Nat.mul_le_mul_left (n - 1) hnt
  have h25 : 2 * n - 5 = 2 * (n - 3) + 1 := by omega
  have hmul : (n - 1) * (2 * n - 5) = 2 * ((n - 1) * (n - 3)) + (n - 1) := by
    rw [h25, Nat.mul_add]
    have hcomm : (n - 1) * (2 * (n - 3)) = 2 * ((n - 1) * (n - 3)) := by rw [Nat.mul_left_comm]
    rw [hcomm, Nat.mul_one]
  have hn2 : n * n = n * (n - 3) + 3 * n := by
    calc
      n * n = ((n - 3) + 3) * n :=
        congrArg (fun x => x * n) (show n = (n - 3) + 3 by omega)
      _ = (n - 3) * n + 3 * n := by rw [Nat.add_mul]
      _ = n * (n - 3) + 3 * n := by rw [Nat.mul_comm (n - 3) n]
  have h2n : 2 * n * n = 2 * (n * (n - 3)) + 6 * n := by
    rw [Nat.mul_assoc 2 n n, hn2, Nat.mul_add]
    omega
  have hn3 : n * (n - 3) = (n - 1) * (n - 3) + (n - 3) := by
    calc
      n * (n - 3) = ((n - 1) + 1) * (n - 3) :=
        congrArg (fun x => x * (n - 3)) (show n = (n - 1) + 1 by omega)
      _ = (n - 1) * (n - 3) + 1 * (n - 3) := by rw [Nat.add_mul]
      _ = (n - 1) * (n - 3) + (n - 3) := by rw [Nat.one_mul]
  have hcmp : 2 * ((n - 1) * (n - 3)) + (n - 1) < 2 * (n * (n - 3)) + 6 := by
    rw [hn3, Nat.mul_add]
    omega
  have h2 : 6 * n + (n - 1) * (2 * n - 5) < 2 * n * n + 6 := by
    rw [hmul, h2n]
    omega
  have h2' : 6 * n + (n - 1) * (2 * n - 5) < 2 * (n * (n - 3)) + 6 * n + 6 := by
    rw [h2n] at h2
    exact h2
  have hgoal : 2 * n * n + 6 = 2 * (n * (n - 3)) + 6 * n + 6 := by
    rw [h2n]
  rw [hgoal]
  omega

theorem thm1_final_nonempty (n t p' : Nat) (hn : 7 <= n) (ht : 1 <= t) (hp : 2 <= p')
    (h : 2 * t + p' + 3 <= n) :
    2 * n * n + 6 > 6 * n + (n - 1) * (n + t) := by
  have h5 : 2 * t + 5 <= n := by omega
  exact final_core n t hn ht h5

-- ---------------------------------------------------------------------------
-- Axiom audit (must report no axioms / no sorryAx for every theorem below)
-- ---------------------------------------------------------------------------

#print axioms thm1_type2a_margin
#print axioms thm1_type2b_margin
#print axioms thm1_final_nonempty
#print axioms ramsey_superadditivity
#print axioms claim22_blue_embedding
