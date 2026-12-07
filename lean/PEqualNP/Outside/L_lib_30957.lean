import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30957_aux

inductive Cert where
  | leaf (P Q : List ℕ) (i j : ℕ) : Cert
  | dead (v : ℕ) : Cert
  | split (v w : ℕ) (yes no : Cert) : Cert

def setBit (T u : ℕ) : ℕ := Nat.lor T (Nat.pow 2 u)

def bit (T l : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div T (Nat.pow 2 l)) 2) 1

theorem bit_eq_testBit (T l : ℕ) : bit T l = T.testBit l := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem setBit_testBit (T u l : ℕ) :
    (setBit T u).testBit l = (T.testBit l || decide (u = l)) := by
  change (T ||| 2 ^ u).testBit l = _
  rw [Nat.testBit_or, Nat.testBit_two_pow]

def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as => if Nat.beq x a then true else memNat x as

theorem memNat_true {x : ℕ} : ∀ {l : List ℕ}, memNat x l = true → x ∈ l
  | [], h => Bool.noConfusion h
  | a :: as, h => by
    unfold memNat at h
    cases hq : Nat.beq x a
    · rw [hq] at h; exact List.mem_cons_of_mem a (memNat_true h)
    · exact (Nat.eq_of_beq_eq_true hq) ▸ List.mem_cons_self

theorem sub_of_land {R G : ℕ} (h : Nat.beq (Nat.land R G) R = true) :
    ∀ l, R.testBit l = true → G.testBit l = true := by
  intro l hl
  have heq : Nat.land R G = R := Nat.eq_of_beq_eq_true h
  have htb : (R &&& G).testBit l = R.testBit l := congrArg (fun x => x.testBit l) heq
  rw [Nat.testBit_and, hl] at htb
  simpa using htb

def chainCodes : List ℕ → List ℕ
  | x :: y :: r => (64 * x + y) :: chainCodes (y :: r)
  | _ => []

def lastD : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | _ :: y :: r => lastD (y :: r)

def headIs (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: _ => Nat.beq x a

def maskOf (P : List ℕ) : ℕ := P.foldl setBit 0

def lassoCodes (P : List ℕ) (i : ℕ) : List ℕ := (64 * lastD P + P.getD i 0) :: chainCodes P

def lassoOK (n a : ℕ) (P : List ℕ) (i : ℕ) : Bool :=
  headIs a P && Nat.blt i P.length && P.all (fun x => Nat.blt x n)

def deadCodes (n : ℕ) (N : List (List ℕ)) (v : ℕ) : List ℕ :=
  ((List.range n).filter (fun w => !(Nat.beq w v || memNat w (N.getD v [])))).map (fun w => 64 * v + w)

def subB (R G : ℕ) : Bool := Nat.beq (Nat.land R G) R

def chk (n : ℕ) (N : List (List ℕ)) (a b : ℕ) : Cert → ℕ → ℕ → Bool
  | .leaf P Q i j, G, _ =>
      lassoOK n a P i && lassoOK n b Q j && subB (maskOf (lassoCodes P i ++ lassoCodes Q j)) G &&
        Nat.beq (Nat.land (maskOf P) (maskOf Q)) 0
  | .dead v, _, X =>
      Nat.blt v n && Nat.ble (N.getD v []).length 2 && subB (maskOf (deadCodes n N v)) X
  | .split v w y no, G, X =>
      Nat.blt v n && Nat.blt w n &&
        chk n N a b y (setBit G (64 * v + w)) X && chk n N a b no G (setBit X (64 * v + w))

def adjB (n : ℕ) (N : List (List ℕ)) (G : ℕ) : Bool :=
  (List.range n).all (fun u => (List.range n).all (fun w => !(bit G (64 * u + w)) || memNat w (N.getD u [])))

def chkTop (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (L : List ℕ) (c : Cert) : Bool :=
  adjB n N (maskOf L) && chk n N a b c (maskOf L) 0

theorem chain_closed (C : ℕ → Prop) :
    ∀ P : List ℕ, (∀ c ∈ chainCodes P, C c) → ∀ z ∈ P, (∃ y ∈ P, C (64 * z + y)) ∨ lastD P = z
  | [], _, z, hz => by cases hz
  | [x], _, z, hz => by
    right
    simp only [List.mem_singleton] at hz
    rw [hz]; rfl
  | x :: y :: r, h, z, hz => by
    simp only [chainCodes, List.mem_cons, forall_eq_or_imp] at h
    rcases List.mem_cons.mp hz with rfl | hz2
    · exact Or.inl ⟨y, by simp, h.1⟩
    · rcases chain_closed C (y :: r) h.2 z hz2 with ⟨y2, hy2, ha⟩ | hl
      · exact Or.inl ⟨y2, List.mem_cons_of_mem _ hy2, ha⟩
      · right
        simpa only [lastD] using hl

theorem lasso_closed (n a : ℕ) (C : ℕ → Prop)
    (P : List ℕ) (i : ℕ) (h : lassoOK n a P i = true) (hC : ∀ c ∈ lassoCodes P i, C c) :
    a ∈ P ∧ (∀ z ∈ P, z < n) ∧ ∀ z ∈ P, ∃ y ∈ P, C (64 * z + y) := by
  simp only [lassoOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hh, hi⟩, hr⟩ := h
  have hi2 : i < P.length := Nat.le_of_ble_eq_true hi
  simp only [lassoCodes, List.mem_cons, forall_eq_or_imp] at hC
  refine ⟨?_, fun z hz => Nat.le_of_ble_eq_true (hr z hz), ?_⟩
  · cases P with
    | nil => exact Bool.noConfusion hh
    | cons x r =>
      have hx : x = a := Nat.eq_of_beq_eq_true hh
      rw [← hx]; exact List.mem_cons_self
  · intro z hz
    rcases chain_closed C P hC.2 z hz with h1 | h2
    · exact h1
    · refine ⟨P.getD i 0, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
        exact List.getElem_mem hi2
      · rw [← h2]; exact hC.1

theorem walk_of_closed (M : List (List ℕ)) (S : List ℕ) (a : ℕ) (ha : a ∈ S)
    (hcl : ∀ z ∈ S, ∃ y ∈ S, y ∈ M.getD z []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ ∀ t, p t ∈ S ∧ p (t + 1) ∈ M.getD (p t) [] := by
  classical
  let f : ℕ → ℕ := fun x => if h : x ∈ S then Classical.choose (hcl x h) else x
  have hf : ∀ x, x ∈ S → f x ∈ S ∧ f x ∈ M.getD x [] := by
    intro x hx
    have hs := Classical.choose_spec (hcl x hx)
    simp only [f]
    split
    · exact hs
    · next h2 => exact absurd hx h2
  have hin : ∀ t, f^[t] a ∈ S := by
    intro t
    induction t with
    | zero => exact ha
    | succ t ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  refine ⟨fun t => f^[t] a, rfl, fun t => ⟨hin t, ?_⟩⟩
  show f^[t + 1] a ∈ M.getD (f^[t] a) []
  rw [Function.iterate_succ_apply']; exact (hf _ (hin t)).2

theorem mask_mem : ∀ (P : List ℕ) (acc x : ℕ),
    (acc.testBit x = true ∨ x ∈ P) → (P.foldl setBit acc).testBit x = true
  | [], acc, x, h => by
    rcases h with h | h
    · exact h
    · cases h
  | y :: r, acc, x, h => by
    rw [List.foldl_cons]
    apply mask_mem r
    rcases h with h | h
    · left; rw [setBit_testBit, h]; rfl
    · rcases List.mem_cons.mp h with rfl | h
      · left; rw [setBit_testBit]; simp
      · right; exact h

theorem mask_disj (P Q : List ℕ) (h : Nat.beq (Nat.land (maskOf P) (maskOf Q)) 0 = true) :
    ∀ x ∈ P, ∀ y ∈ Q, x ≠ y := by
  intro x hx y hy he
  subst he
  have h0 : maskOf P &&& maskOf Q = 0 := Nat.eq_of_beq_eq_true h
  have hp : (maskOf P).testBit x = true := mask_mem P 0 x (Or.inr hx)
  have hq : (maskOf Q).testBit x = true := mask_mem Q 0 x (Or.inr hy)
  have h1 : (maskOf P &&& maskOf Q).testBit x = true := by
    rw [Nat.testBit_and, hp, hq]; rfl
  rw [h0] at h1
  simp at h1

theorem mask_bit (P : List ℕ) (x : ℕ) (hx : x ∈ P) : (maskOf P).testBit x = true :=
  mask_mem P 0 x (Or.inr hx)

theorem sound (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (L : List ℕ) (c : Cert) (hn : n ≤ 64)
    (h : chkTop n N a b L c = true) :
    ∀ M : List (List ℕ), M.length = n →
      (∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  let Goal := ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
    (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
    (∀ i j : ℕ, p i ≠ q j)
  rw [chkTop, Bool.and_eq_true] at h
  obtain ⟨hadj, h⟩ := h
  suffices aux : ∀ (d : Cert) (G X : ℕ),
      (∀ u x, u < n → x < n → G.testBit (64 * u + x) = true → x ∈ M.getD u []) →
      (∀ u x, u < n → x < n → X.testBit (64 * u + x) = true → x ∉ M.getD u []) →
      chk n N a b d G X = true → Goal by
    refine aux c (maskOf L) 0 ?_ ?_ h
    · intro u x hu hx hb
      simp only [adjB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        bit_eq_testBit] at hadj
      rcases hadj u hu x hx with h1 | h1
      · rw [h1] at hb; exact Bool.noConfusion hb
      · exact (hM u hu).1 _ (memNat_true h1)
    · intro u x _ _ hb
      simp at hb
  intro d
  induction d with
  | leaf Pl Ql i j =>
    intro G X hG _ hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hp, hq⟩, hs⟩, hd⟩ := hc
    have hC : ∀ k ∈ lassoCodes Pl i ++ lassoCodes Ql j, G.testBit k = true :=
      fun k hk => sub_of_land hs k (mask_bit _ k hk)
    obtain ⟨haP, hrP, hclP⟩ := lasso_closed n a (fun k => G.testBit k = true) Pl i hp
      (fun k hk => hC k (List.mem_append_left _ hk))
    obtain ⟨hbQ, hrQ, hclQ⟩ := lasso_closed n b (fun k => G.testBit k = true) Ql j hq
      (fun k hk => hC k (List.mem_append_right _ hk))
    obtain ⟨p, hp0, hpw⟩ := walk_of_closed M Pl a haP
      (fun z hz => by
        obtain ⟨y, hy, hk⟩ := hclP z hz
        exact ⟨y, hy, hG z y (hrP z hz) (hrP y hy) hk⟩)
    obtain ⟨q, hq0, hqw⟩ := walk_of_closed M Ql b hbQ
      (fun z hz => by
        obtain ⟨y, hy, hk⟩ := hclQ z hz
        exact ⟨y, hy, hG z y (hrQ z hz) (hrQ y hy) hk⟩)
    exact ⟨p, q, hp0, hq0, fun t => ⟨(hpw t).2, (hqw t).2⟩,
      fun s t => mask_disj Pl Ql hd _ (hpw s).1 _ (hqw t).1⟩
  | dead v =>
    intro G X _ hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨hv2, hlen2⟩, hs⟩ := hc
    have hv : v < n := Nat.le_of_ble_eq_true hv2
    have hlen : (N.getD v []).length ≤ 2 := Nat.le_of_ble_eq_true hlen2
    obtain ⟨_, hvalid, hcard⟩ := hM v hv
    have sub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
      intro w hw
      have hm := List.mem_toFinset.mp hw
      obtain ⟨hlt, hne⟩ := hvalid w hm
      by_contra hnot
      have hnm : memNat w (N.getD v []) = false := by
        cases hq : memNat w (N.getD v []) with
        | false => rfl
        | true => exact (hnot (List.mem_toFinset.mpr (memNat_true hq))).elim
      have hnv : Nat.beq w v = false := by
        cases hq : Nat.beq w v with
        | false => rfl
        | true => exact (hne (Nat.eq_of_beq_eq_true hq)).elim
      have hin : 64 * v + w ∈ deadCodes n N v := by
        unfold deadCodes
        refine List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩, rfl⟩
        rw [hnv, hnm]; rfl
      exact hX v w hv hlt (sub_of_land hs _ (mask_bit _ _ hin)) hm
    have hle := Finset.card_le_card sub
    have hbound := (N.getD v []).toFinset_card_le
    omega
  | split v w y no iy ino =>
    intro G X hG hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hv2, hw2⟩, hy⟩, hno⟩ := hc
    have hv : v < n := Nat.le_of_ble_eq_true hv2
    have hw : w < n := Nat.le_of_ble_eq_true hw2
    by_cases hm : w ∈ M.getD v []
    · apply iy (setBit G (64 * v + w)) X _ hX hy
      intro u x hu hx hb
      rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact hG u x hu hx hb
      · have h1 : v = u := by omega
        have h2 : w = x := by omega
        subst h1; subst h2; exact hm
    · apply ino G (setBit X (64 * v + w)) hG _ hno
      intro u x hu hx hb
      rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact hX u x hu hx hb
      · have h1 : v = u := by omega
        have h2 : w = x := by omega
        subst h1; subst h2; exact hm

def NN : List (List ℕ) := [[1, 4], [4, 5], [0, 1], [1, 4], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [1, 17], [2, 3]]

def arcs : List ℕ := [1,4,68,69,128,129,193,196,261,262,326,327,391,392,456,457,521,522,586,587,651,652,716,717,781,782,846,847,911,912,976,977,1025,1041,1090,1091]

noncomputable def d19 : Cert := (.split 5 0 (.leaf [2,0,1,5] [3,4,6,7,9,11,13,15,17] 1 0) (.split 5 1 (.leaf [2,1,5] [3,4,6,7,9,11,13,15,17] 1 0) (.split 5 2 (.leaf [2,1,5] [3,4,6,7,9,11,13,15,17] 0 0) (.split 5 3 (.leaf [2,0,4,6,7,9,11,13,15,17] [3,1,5] 0 0) (.split 5 4 (.leaf [2,0,4,5] [3,1,7,8,10,12,14,16] 2 1) (.split 5 8 (.leaf [2,1,5,8,10,12,14,16] [3,4,6,7,9,11,13,15,17] 1 0) (.split 5 9 (.leaf [2,1,7,8,10,12,14,16] [3,4,5,9,11,13,15,17] 1 0) (.split 5 10 (.leaf [2,1,5,10,12,14,16] [3,4,6,7,9,11,13,15,17] 1 0) (.split 5 11 (.leaf [2,0,4,5,11,13,15,17] [3,1,7,8,10,12,14,16] 0 1) (.split 5 12 (.leaf [2,1,5,12,14,16] [3,4,6,7,9,11,13,15,17] 1 0) (.split 5 13 (.leaf [2,0,4,5,13,15,17] [3,1,7,8,10,12,14,16] 0 1) (.split 5 14 (.leaf [2,1,5,14,16] [3,4,6,7,9,11,13,15,17] 1 0) (.split 5 15 (.leaf [2,0,4,5,15,17] [3,1,7,8,10,12,14,16] 0 1) (.split 5 16 (.leaf [2,1,5,16] [3,4,6,7,9,11,13,15,17] 1 0) (.split 5 17 (.leaf [2,0,4,5,17] [3,1,7,8,10,12,14,16] 0 1) (.dead 5))))))))))))))))
noncomputable def d36 : Cert := (.split 7 0 (.leaf [2,0,1,5,7] [3,4,6,8,9,11,13,15,17] 1 0) (.split 7 1 (.leaf [2,1,5,7] [3,4,6,8,9,11,13,15,17] 1 0) (.split 7 2 (.leaf [2,1,5,7] [3,4,6,8,9,11,13,15,17] 0 0) (.split 7 3 (.leaf [2,0,4,6,8,9,11,13,15,17] [3,1,5,7] 0 0) (.split 7 4 (.leaf [2,0,4,5,7] [3,1,9,10,12,14,16] 2 1) (.split 7 5 (.leaf [2,1,5,7] [3,4,6,8,9,11,13,15,17] 2 0) (.split 7 6 (.leaf [2,0,4,6,7] [3,1,9,10,12,14,16] 3 1) (.split 7 10 (.leaf [2,1,5,7,10,12,14,16] [3,4,6,8,9,11,13,15,17] 1 0) (.split 7 11 (.leaf [2,1,9,10,12,14,16] [3,4,5,7,11,13,15,17] 1 0) (.split 7 12 (.leaf [2,1,5,7,12,14,16] [3,4,6,8,9,11,13,15,17] 1 0) (.split 7 13 (.leaf [2,1,9,10,12,14,16] [3,4,5,7,13,15,17] 1 0) (.split 7 14 (.leaf [2,1,5,7,14,16] [3,4,6,8,9,11,13,15,17] 1 0) (.split 7 15 (.leaf [2,0,4,5,7,15,17] [3,1,9,10,12,14,16] 0 1) (.split 7 16 (.leaf [2,1,5,7,16] [3,4,6,8,9,11,13,15,17] 1 0) (.split 7 17 (.leaf [2,0,4,5,7,17] [3,1,9,10,12,14,16] 0 1) (.dead 7))))))))))))))))
noncomputable def d53 : Cert := (.split 9 0 (.leaf [2,0,1,5,7,9] [3,4,6,8,10,11,13,15,17] 1 0) (.split 9 1 (.leaf [2,1,5,7,9] [3,4,6,8,10,11,13,15,17] 1 0) (.split 9 2 (.leaf [2,1,5,7,9] [3,4,6,8,10,11,13,15,17] 0 0) (.split 9 3 (.leaf [2,0,4,6,8,10,11,13,15,17] [3,1,5,7,9] 0 0) (.split 9 4 (.leaf [2,0,4,5,7,9] [3,1,11,12,14,16] 2 1) (.split 9 5 (.leaf [2,1,5,7,9] [3,4,6,8,10,11,13,15,17] 2 0) (.split 9 6 (.leaf [2,0,4,6,7,9] [3,1,11,12,14,16] 3 1) (.split 9 7 (.leaf [2,1,5,7,9] [3,4,6,8,10,11,13,15,17] 3 0) (.split 9 8 (.leaf [2,0,4,6,8,9] [3,1,11,12,14,16] 4 1) (.split 9 12 (.leaf [2,1,5,7,9,12,14,16] [3,4,6,8,10,11,13,15,17] 1 0) (.split 9 13 (.leaf [2,1,11,12,14,16] [3,4,5,7,9,13,15,17] 1 0) (.split 9 14 (.leaf [2,1,5,7,9,14,16] [3,4,6,8,10,11,13,15,17] 1 0) (.split 9 15 (.leaf [2,1,11,12,14,16] [3,4,5,7,9,15,17] 1 0) (.split 9 16 (.leaf [2,1,5,7,9,16] [3,4,6,8,10,11,13,15,17] 1 0) (.split 9 17 (.leaf [2,1,11,12,14,16] [3,4,5,7,9,17] 1 0) (.dead 9))))))))))))))))
noncomputable def d70 : Cert := (.split 11 0 (.leaf [2,0,1,5,7,9,11] [3,4,6,8,10,12,13,15,17] 1 0) (.split 11 1 (.leaf [2,1,5,7,9,11] [3,4,6,8,10,12,13,15,17] 1 0) (.split 11 2 (.leaf [2,1,5,7,9,11] [3,4,6,8,10,12,13,15,17] 0 0) (.split 11 3 (.leaf [2,0,4,6,8,10,12,13,15,17] [3,1,5,7,9,11] 0 0) (.split 11 4 (.leaf [2,1,13,14,16] [3,4,5,7,9,11] 1 1) (.split 11 5 (.leaf [2,1,5,7,9,11] [3,4,6,8,10,12,13,15,17] 2 0) (.split 11 6 (.leaf [2,1,13,14,16] [3,4,6,7,9,11] 1 2) (.split 11 7 (.leaf [2,1,5,7,9,11] [3,4,6,8,10,12,13,15,17] 3 0) (.split 11 8 (.leaf [2,1,13,14,16] [3,4,6,8,9,11] 1 3) (.split 11 9 (.leaf [2,1,5,7,9,11] [3,4,6,8,10,12,13,15,17] 4 0) (.split 11 10 (.leaf [2,1,13,14,16] [3,4,6,8,10,11] 1 4) (.split 11 14 (.leaf [2,1,5,7,9,11,14,16] [3,4,6,8,10,12,13,15,17] 1 0) (.split 11 15 (.leaf [2,1,13,14,16] [3,4,5,7,9,11,15,17] 1 0) (.split 11 16 (.leaf [2,1,5,7,9,11,16] [3,4,6,8,10,12,13,15,17] 1 0) (.split 11 17 (.leaf [2,1,13,14,16] [3,4,5,7,9,11,17] 1 0) (.dead 11))))))))))))))))
noncomputable def d87 : Cert := (.split 13 0 (.leaf [2,0,1,5,7,9,11,13] [3,4,6,8,10,12,14,15,17] 1 0) (.split 13 1 (.leaf [2,1,5,7,9,11,13] [3,4,6,8,10,12,14,15,17] 1 0) (.split 13 2 (.leaf [2,1,5,7,9,11,13] [3,4,6,8,10,12,14,15,17] 0 0) (.split 13 3 (.leaf [2,0,4,6,8,10,12,14,15,17] [3,1,5,7,9,11,13] 0 0) (.split 13 4 (.leaf [2,1,15,16] [3,4,5,7,9,11,13] 1 1) (.split 13 5 (.leaf [2,1,5,7,9,11,13] [3,4,6,8,10,12,14,15,17] 2 0) (.split 13 6 (.leaf [2,1,15,16] [3,4,6,7,9,11,13] 1 2) (.split 13 7 (.leaf [2,1,5,7,9,11,13] [3,4,6,8,10,12,14,15,17] 3 0) (.split 13 8 (.leaf [2,1,15,16] [3,4,6,8,9,11,13] 1 3) (.split 13 9 (.leaf [2,1,5,7,9,11,13] [3,4,6,8,10,12,14,15,17] 4 0) (.split 13 10 (.leaf [2,1,15,16] [3,4,6,8,10,11,13] 1 4) (.split 13 11 (.leaf [2,1,5,7,9,11,13] [3,4,6,8,10,12,14,15,17] 5 0) (.split 13 12 (.leaf [2,1,15,16] [3,4,6,8,10,12,13] 1 5) (.split 13 16 (.leaf [2,1,5,7,9,11,13,16] [3,4,6,8,10,12,14,15,17] 1 0) (.split 13 17 (.leaf [2,1,15,16] [3,4,5,7,9,11,13,17] 1 0) (.dead 13))))))))))))))))
noncomputable def d104 : Cert := (.split 15 0 (.leaf [2,0,1,5,7,9,11,13,15] [3,4,6,8,10,12,14,16,17] 1 0) (.split 15 1 (.leaf [2,1,5,7,9,11,13,15] [3,4,6,8,10,12,14,16,17] 1 0) (.split 15 2 (.leaf [2,1,5,7,9,11,13,15] [3,4,6,8,10,12,14,16,17] 0 0) (.split 15 3 (.leaf [2,0,4,6,8,10,12,14,16,17] [3,1,5,7,9,11,13,15] 0 0) (.split 15 4 (.leaf [2,1,17] [3,4,5,7,9,11,13,15] 0 1) (.split 15 5 (.leaf [2,1,5,7,9,11,13,15] [3,4,6,8,10,12,14,16,17] 2 0) (.split 15 6 (.leaf [2,1,17] [3,4,6,7,9,11,13,15] 0 2) (.split 15 7 (.leaf [2,1,5,7,9,11,13,15] [3,4,6,8,10,12,14,16,17] 3 0) (.split 15 8 (.leaf [2,1,17] [3,4,6,8,9,11,13,15] 0 3) (.split 15 9 (.leaf [2,1,5,7,9,11,13,15] [3,4,6,8,10,12,14,16,17] 4 0) (.split 15 10 (.leaf [2,1,17] [3,4,6,8,10,11,13,15] 0 4) (.split 15 11 (.leaf [2,1,5,7,9,11,13,15] [3,4,6,8,10,12,14,16,17] 5 0) (.split 15 12 (.leaf [2,1,17] [3,4,6,8,10,12,13,15] 0 5) (.split 15 13 (.leaf [2,1,5,7,9,11,13,15] [3,4,6,8,10,12,14,16,17] 6 0) (.split 15 14 (.leaf [2,1,17] [3,4,6,8,10,12,14,15] 0 6) (.dead 15))))))))))))))))
noncomputable def d105 : Cert := (.split 1 0 (.leaf [2,0,1] [3,4,5,7,9,11,13,15,17] 1 0) (.split 1 2 (.leaf [2,1] [3,4,5,7,9,11,13,15,17] 0 0) (.split 1 3 (.leaf [2,0,4,5,7,9,11,13,15,17] [3,1] 0 0) (.split 1 6 (.leaf [2,1,6,8,10,12,14,16] [3,4,5,7,9,11,13,15,17] 1 0) (.split 1 7 d19 (.split 1 8 (.leaf [2,1,8,10,12,14,16] [3,4,5,7,9,11,13,15,17] 1 0) (.split 1 9 d36 (.split 1 10 (.leaf [2,1,10,12,14,16] [3,4,5,7,9,11,13,15,17] 1 0) (.split 1 11 d53 (.split 1 12 (.leaf [2,1,12,14,16] [3,4,5,7,9,11,13,15,17] 1 0) (.split 1 13 d70 (.split 1 14 (.leaf [2,1,14,16] [3,4,5,7,9,11,13,15,17] 1 0) (.split 1 15 d87 (.split 1 16 (.leaf [2,1,16] [3,4,5,7,9,11,13,15,17] 1 0) (.split 1 17 d104 (.dead 1))))))))))))))))
noncomputable def cert : Cert := d105

set_option maxRecDepth 100000 in
theorem ok : chkTop 18 NN 2 3 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30957_aux

theorem PEqualNP.Outside.L_lib_30957 : let N : List (List ℕ) := [[1, 4], [4, 5], [0, 1], [1, 4], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [1, 17], [2, 3]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30957_aux.sound 18 PEqualNP.Outside.L_lib_30957_aux.NN 2 3 PEqualNP.Outside.L_lib_30957_aux.arcs PEqualNP.Outside.L_lib_30957_aux.cert (by decide) PEqualNP.Outside.L_lib_30957_aux.ok
