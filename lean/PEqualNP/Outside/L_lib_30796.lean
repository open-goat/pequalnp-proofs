import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30796_aux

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

def NN : List (List ℕ) := [[1, 2], [2, 13], [3, 4], [4, 5], [5, 6], [6, 7], [7, 15], [8, 9], [9, 16], [10, 17], [11, 12], [0, 12], [0, 1], [2, 14], [2, 3], [7, 8], [9, 10], [10, 11]]

def arcs : List ℕ := [1,2,66,77,131,132,196,197,261,262,326,327,391,399,456,457,521,528,586,593,651,652,704,716,768,769,834,846,898,899,967,968,1033,1034,1098,1099]

noncomputable def l13 : Cert := (.leaf [2,4,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l14 : Cert := (.leaf [2,4] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l15 : Cert := (.leaf [2,4,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,14,3] 0 0)
noncomputable def l16 : Cert := (.leaf [2,4,9,17,11,0] [5,7,8,16,10,12,1,13,14,3] 0 0)
noncomputable def l17 : Cert := (.leaf [2,4,11,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l18 : Cert := (.leaf [2,4,17,11,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l28 : Cert := (.leaf [2,4,6,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l29 : Cert := (.leaf [2,4,6] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l30 : Cert := (.leaf [2,4,6] [5,7,9,10,12,1,13,14,3] 1 0)
noncomputable def l31 : Cert := (.leaf [2,4,6,9,17,11,0] [5,7,8,16,10,12,1,13,14,3] 0 0)
noncomputable def l32 : Cert := (.leaf [2,4,6,11,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l33 : Cert := (.leaf [2,4,6,17,11,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l34 : Cert := (.leaf [2,4,6,15,8,9,10,11,0] [5,7,1,13,14,3] 0 0)
noncomputable def l35 : Cert := (.leaf [2,4,6,15,8,9,10,11,0] [5,7,3] 0 0)
noncomputable def l36 : Cert := (.leaf [2,4,6,15,8,9,10,11,0] [5,7] 0 0)
noncomputable def l37 : Cert := (.leaf [2,4,6,15,8,9,17,11,0] [5,7,10,12,1,13,14,3] 0 0)
noncomputable def l38 : Cert := (.leaf [2,4,6,15,8,9,10,11,0] [5,7,12,1,13,14,3] 0 0)
noncomputable def l39 : Cert := (.leaf [2,4,6,15,8,9,10,11,0] [5,7,13,14,3] 0 0)
noncomputable def l40 : Cert := (.leaf [2,4,6,15,8,9,10,11,0] [5,7,14,3] 0 0)
noncomputable def l41 : Cert := (.leaf [2,4,6,15,8,9,17,11,0] [5,7,16,10,12,1,13,14,3] 0 0)
noncomputable def l42 : Cert := (.leaf [2,4,6,15,8,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l43 : Cert := (.leaf [2,4,6,15,8] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l44 : Cert := (.leaf [2,4,6,15,8] [5,7,9,10,12,1,13,14,3] 1 0)
noncomputable def l45 : Cert := (.leaf [2,4,6,15,8] [5,7,9,10,12,1,13,14,3] 2 0)
noncomputable def l46 : Cert := (.leaf [2,4,6,15,8,11,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l47 : Cert := (.leaf [2,4,6,15,8] [5,7,9,10,12,1,13,14,3] 3 0)
noncomputable def l48 : Cert := (.leaf [2,4,6,15,8,17,11,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l49 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,1,13,14,3] 0 0)
noncomputable def l50 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,3] 0 0)
noncomputable def l51 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9] 0 0)
noncomputable def l52 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9] 0 1)
noncomputable def l53 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,12,1,13,14,3] 0 0)
noncomputable def l54 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,13,14,3] 0 0)
noncomputable def l55 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,14,3] 0 0)
noncomputable def l56 : Cert := (.leaf [2,4,6,15,8,16,10,0] [5,7,9,17,11,12,1,13,14,3] 0 0)
noncomputable def l57 : Cert := (.leaf [2,4,6,15,8,16,10] [5,7,9,17,11,0,1,13,14,3] 0 0)
noncomputable def l58 : Cert := (.leaf [2,4,6,15,8,16,10] [5,7,9,17,11,0,1,13,14,3] 1 0)
noncomputable def l59 : Cert := (.leaf [2,4,6,15,8,16,10] [5,7,9,17,11,0,1,13,14,3] 2 0)
noncomputable def l60 : Cert := (.leaf [2,4,6,15,8,16,10] [5,7,9,17,11,0,1,13,14,3] 4 0)
noncomputable def l61 : Cert := (.leaf [2,4,6,15,8,16,10] [5,7,9,17,11,0,1,13,14,3] 3 0)
noncomputable def l62 : Cert := (.leaf [2,4,6,15,8,16,10] [5,7,9,17,11,0,1,13,14,3] 5 0)
noncomputable def l63 : Cert := (.leaf [2,4,6,15,8,16,10,12,0] [5,7,9,17,11,1,13,14,3] 0 0)
noncomputable def l64 : Cert := (.leaf [2,4,6,15,8,16,10,12,0] [5,7,9,17,11,3] 0 0)
noncomputable def l65 : Cert := (.leaf [2,4,6,15,8,16,10,12,0] [5,7,9,17,11] 0 0)
noncomputable def l66 : Cert := (.leaf [2,4,6,15,8,16,10,12,0] [5,7,9,17,11] 0 1)
noncomputable def l67 : Cert := (.leaf [2,4,6,15,8,16,10,12,0] [5,7,9,17,11] 0 2)
noncomputable def l68 : Cert := (.leaf [2,4,6,15,8,16,10,12,0] [5,7,9,17,11,13,14,3] 0 0)
noncomputable def l69 : Cert := (.leaf [2,4,6,15,8,16,10,12,0] [5,7,9,17,11,14,3] 0 0)
noncomputable def l70 : Cert := (.leaf [2,4,6,15,8,16,10,12,0] [5,7,9,17,11] 0 3)
noncomputable def l71 : Cert := (.leaf [2,4,6,15,8,16,10,12] [5,7,9,17,11,0,1,13,14,3] 0 0)
noncomputable def l72 : Cert := (.leaf [2,4,6,15,8,16,10,12] [5,7,9,17,11,0,1,13,14,3] 1 0)
noncomputable def l73 : Cert := (.leaf [2,4,6,15,8,16,10,12] [5,7,9,17,11,0,1,13,14,3] 2 0)
noncomputable def l74 : Cert := (.leaf [2,4,6,15,8,16,10,12] [5,7,9,17,11,0,1,13,14,3] 4 0)
noncomputable def l75 : Cert := (.leaf [2,4,6,15,8,16,10,12] [5,7,9,17,11,0,1,13,14,3] 6 0)
noncomputable def l76 : Cert := (.leaf [2,4,6,15,8,16,10,12] [5,7,9,17,11,0,1,13,14,3] 3 0)
noncomputable def l77 : Cert := (.leaf [2,4,6,15,8,16,10,12] [5,7,9,17,11,0,1,13,14,3] 5 0)
noncomputable def l78 : Cert := (.leaf [2,4,6,15,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l79 : Cert := (.leaf [2,4,6,15] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l80 : Cert := (.leaf [2,4,6,15] [5,7,9,10,12,1,13,14,3] 1 0)
noncomputable def l81 : Cert := (.leaf [2,4,6,15] [5,7,9,10,12,1,13,14,3] 2 0)
noncomputable def l82 : Cert := (.leaf [2,4,6,15,9,17,11,0] [5,7,8,16,10,12,1,13,14,3] 0 0)
noncomputable def l83 : Cert := (.leaf [2,4,6,15,11,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l84 : Cert := (.leaf [2,4,6,15,17,11,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l85 : Cert := (.leaf [2,4,6,15,8,16,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l86 : Cert := (.leaf [2,4,6,15,8,16] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l87 : Cert := (.leaf [2,4,6,15,8,16] [5,7,9,10,12,1,13,14,3] 1 0)
noncomputable def l88 : Cert := (.leaf [2,4,6,15,8,16] [5,7,9,10,12,1,13,14,3] 2 0)
noncomputable def l89 : Cert := (.leaf [2,4,6,15,8,16] [5,7,9,10,12,1,13,14,3] 4 0)
noncomputable def l90 : Cert := (.leaf [2,4,6,15,8,16,11,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l91 : Cert := (.leaf [2,4,6,15,8,16] [5,7,9,10,12,1,13,14,3] 3 0)
noncomputable def l92 : Cert := (.leaf [2,4,6,15,8,16,17,11,0] [5,7,9,10,12,1,13,14,3] 0 0)
noncomputable def l93 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,17,1,13,14,3] 0 0)
noncomputable def l94 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,17,3] 0 0)
noncomputable def l95 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,17] 0 0)
noncomputable def l96 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,17] 0 1)
noncomputable def l97 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,17] 0 2)
noncomputable def l98 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,17,12,1,13,14,3] 0 0)
noncomputable def l99 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,17,13,14,3] 0 0)
noncomputable def l100 : Cert := (.leaf [2,4,6,15,8,16,10,11,0] [5,7,9,17,14,3] 0 0)
noncomputable def l152 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1,4] 0 0)
noncomputable def l153 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1] 0 0)
noncomputable def l154 : Cert := (.leaf [2,3,0] [5,6,7,9,10,12,1] 0 1)
noncomputable def l155 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1] 0 1)
noncomputable def l156 : Cert := (.leaf [2,3,0] [5,7,8,9,10,12,1] 0 2)
noncomputable def l157 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1] 0 2)
noncomputable def l158 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1] 0 3)
noncomputable def l159 : Cert := (.leaf [2,3,0] [5,7,9,10,11,12,1] 0 4)
noncomputable def l160 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1] 0 4)
noncomputable def l161 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1,15] 0 1)
noncomputable def l162 : Cert := (.leaf [2,3,0] [5,7,8,16,10,12,1] 0 3)
noncomputable def l163 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1,17] 0 3)
noncomputable def l170 : Cert := (.leaf [2,3,0] [5,7,9,4] 0 0)
noncomputable def l171 : Cert := (.leaf [2,3,0] [5,6,7,9] 0 1)
noncomputable def l172 : Cert := (.leaf [2,3,0] [5,7,8,9] 0 2)
noncomputable def l173 : Cert := (.leaf [2,3,0] [5,7,9,15] 0 1)
noncomputable def l174 : Cert := (.leaf [2,3,0] [5,7,9,16] 0 2)
noncomputable def l185 : Cert := (.leaf [2,3,0] [5,7,9,10,12] 0 0)
noncomputable def l186 : Cert := (.leaf [2,3,0] [5,7,9,10,12] 0 1)
noncomputable def l187 : Cert := (.leaf [2,3,0] [5,7,9,10,12] 0 2)
noncomputable def l188 : Cert := (.leaf [2,3,0] [5,7,9,10,11,12] 0 4)
noncomputable def l189 : Cert := (.leaf [2,3,0] [5,7,9,10,12,17] 0 3)
noncomputable def l190 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1,13] 0 5)
noncomputable def l191 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1,13,4] 0 0)
noncomputable def l192 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1,13] 0 0)
noncomputable def l193 : Cert := (.leaf [2,3,0] [5,6,7,9,10,12,1,13] 0 1)
noncomputable def l194 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1,13] 0 1)
noncomputable def l195 : Cert := (.leaf [2,3,0] [5,7,8,9,10,12,1,13] 0 2)
noncomputable def l196 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1,13] 0 2)
noncomputable def l197 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1,13] 0 3)
noncomputable def l198 : Cert := (.leaf [2,3,0] [5,7,9,10,11,12,1,13] 0 4)
noncomputable def l199 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1,13] 0 4)
noncomputable def l200 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1,13,15] 0 1)
noncomputable def l201 : Cert := (.leaf [2,3,0] [5,7,8,16,10,12,1,13] 0 3)
noncomputable def l202 : Cert := (.leaf [2,3,0] [5,7,9,10,12,1,13,17] 0 3)
noncomputable def l226 : Cert := (.leaf [2,4,6,15,8,16,10,11] [5,7,9,0,1,13,14,3] 0 3)
noncomputable def l231 : Cert := (.leaf [2,3,4,6,15,8,16,10] [5,7,9,17,11,0,1,13,14] 1 5)
noncomputable def l232 : Cert := (.leaf [2,3,4,6,15,8,16,10,12] [5,7,9,17,11,0,1,13,14] 1 5)
noncomputable def l234 : Cert := (.leaf [2,3,4,6,15,8,16] [5,7,9,10,11,0,1,13,14] 1 5)
noncomputable def l236 : Cert := (.leaf [2,4,6,15,8,16,10,12,13] [5,7,9,17,11,0,1] 0 5)
noncomputable def l237 : Cert := (.leaf [2,4,6,15,8,16,10,12,13] [5,7,9,17,11,0,1,3] 0 5)
noncomputable def l238 : Cert := (.leaf [2,4,6,15,8,16,10,12,13] [5,7,9,17,11,0,1,14] 0 5)
noncomputable def l242 : Cert := (.leaf [2,4,6,15,8,16,10,1] [5,7,9,17,11,12,13,14,3] 0 0)
noncomputable def l244 : Cert := (.leaf [2,4,6,15,8,16,1] [5,7,9,10,12,13,14,3] 0 0)
noncomputable def l253 : Cert := (.leaf [2,4,6,15,8,16,10,1] [5,7,9,17,11,12,14,3] 0 0)
noncomputable def l255 : Cert := (.leaf [2,4,6,15,8,16,10,12,14] [5,7,9,17,11,0,1,13] 0 5)
noncomputable def l256 : Cert := (.leaf [2,4,6,15,8,16,10,12,14] [5,7,9,17,11,0,1,13,3] 0 5)
noncomputable def l259 : Cert := (.leaf [2,4,6,15,8,16,1] [5,7,9,10,12,14,3] 0 0)
noncomputable def l273 : Cert := (.leaf [2,3,7,9,10,11,0] [5,6,15,8] 0 0)
noncomputable def l275 : Cert := (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10] 0 0)
noncomputable def l276 : Cert := (.leaf [2,3,7,9,17,11] [5,6,15,8,16,10,12,0,4] 0 0)
noncomputable def l277 : Cert := (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12] 0 0)
noncomputable def l297 : Cert := (.leaf [2,3,7,9,10,11,0] [5,6,15] 0 0)
noncomputable def l298 : Cert := (.leaf [2,3,7,9,10,11,0] [5,6,15,8,16] 0 0)
noncomputable def l325 : Cert := (.leaf [2,4,10,11,0] [5,7,8,16] 0 1)
noncomputable def l333 : Cert := (.leaf [2,3,7,8,16] [5,6,15,10,11,0,4] 2 0)
noncomputable def l334 : Cert := (.leaf [2,3,7,8,16] [5,6,15,12,0,4] 2 0)
noncomputable def l336 : Cert := (.leaf [2,3,7,8,1] [5,6,15,16,10,11,0,4] 0 0)
noncomputable def l337 : Cert := (.leaf [2,3,7,8] [5,6,15,16,10,11,0,4] 2 0)
noncomputable def l338 : Cert := (.leaf [2,3,7,8,10,12,1] [5,6,15,16,9,17,11,0,4] 0 0)
noncomputable def l339 : Cert := (.leaf [2,3,7,8,12,1] [5,6,15,16,10,11,0,4] 0 0)
noncomputable def l345 : Cert := (.leaf [2,3,7,9,10,1] [5,6,15,8,16,12,0,4] 0 0)
noncomputable def l346 : Cert := (.leaf [2,3,7,9,10] [5,6,15,8,16,12,0,4] 2 0)
noncomputable def l347 : Cert := (.leaf [2,3,7,9,10] [5,6,15,8,16,12,0,4] 3 0)
noncomputable def l348 : Cert := (.leaf [2,3,7,9,10,17] [5,6,15,8,16,12,0,4] 4 0)
noncomputable def l362 : Cert := (.leaf [2,4,6,15,8,16,1] [5,7,9,10,17] 0 3)
noncomputable def l363 : Cert := (.leaf [2,4,6,15,8,16,1] [5,7,9,10,11] 0 3)
noncomputable def l365 : Cert := (.leaf [2,4,6,15,8,16,1] [5,7,9,10,12] 0 2)
noncomputable def l366 : Cert := (.leaf [2,4,6,15,8,16,1] [5,7,9,10,11,12] 0 4)
noncomputable def l367 : Cert := (.leaf [2,4,6,15,8,16,1] [5,7,9,10,12,17] 0 3)
noncomputable def l370 : Cert := (.leaf [2,4,6,15,1] [5,7,8,16] 0 1)
noncomputable def l373 : Cert := (.leaf [2,3,7,8,13] [5,6,15,16,10,11,0,4] 0 0)
noncomputable def l374 : Cert := (.leaf [2,3,7,8,14] [5,6,15,16,10,11,0,4] 0 0)
noncomputable def l375 : Cert := (.leaf [2,3,7,9,10,13] [5,6,15,8,16,12,0,4] 0 0)
noncomputable def l376 : Cert := (.leaf [2,3,7,9,10,14] [5,6,15,8,16,12,0,4] 0 0)
noncomputable def l377 : Cert := (.leaf [2,4,6,15,8,16,13] [5,7,9,10,11,0,1] 0 5)
noncomputable def l378 : Cert := (.leaf [2,4,6,15,8,16,13] [5,7,9,10,12,1,3] 0 0)
noncomputable def l380 : Cert := (.leaf [2,4,6,15,8,16,13] [5,7,9,10,12,1] 0 2)
noncomputable def l381 : Cert := (.leaf [2,4,6,15,8,16,13] [5,7,9,10,11,0,1] 0 4)
noncomputable def l383 : Cert := (.leaf [2,4,6,15,8,16,13] [5,7,9,10,12,1,17] 0 3)
noncomputable def l427 : Cert := (.leaf [2,4,6,15,8,16,14] [5,7,9,10,11,0,1,13] 0 5)
noncomputable def l428 : Cert := (.leaf [2,4,6,15,8,16,14] [5,7,9,10,12,1,13,3] 0 0)
noncomputable def l430 : Cert := (.leaf [2,4,6,15,8,16,14] [5,7,9,10,12,1,13] 0 2)
noncomputable def l431 : Cert := (.leaf [2,4,6,15,8,16,14] [5,7,9,10,11,0,1,13] 0 4)
noncomputable def l432 : Cert := (.leaf [2,4,6,15,8,16,14] [5,7,9,10,12,1,13,17] 0 3)
noncomputable def l445 : Cert := (.leaf [2,3,4,6,15,8,16,10] [5,7,9,17,11,0,1,13,14] 1 2)
noncomputable def l450 : Cert := (.leaf [2,3,4,6,15,8,16] [5,7,9,10,12,1,13,14] 1 2)
noncomputable def l553 : Cert := (.leaf [2,3,4,6,15,8,16,10] [5,7,9,17,11,0,1,13,14] 1 4)
noncomputable def l554 : Cert := (.leaf [2,3,4,6,15,8,16,10,12] [5,7,9,17,11,0,1,13,14] 1 4)
noncomputable def l558 : Cert := (.leaf [2,3,4,6,15,8,16] [5,7,9,10,11,0,1,13,14] 1 4)
noncomputable def l580 : Cert := (.leaf [2,3,4,6,15,8,16,10] [5,7,9,17,11,0,1,13,14] 1 3)
noncomputable def l585 : Cert := (.leaf [2,3,4,6,15,8,16] [5,7,9,10,12,1,13,14,17] 1 3)
noncomputable def l622 : Cert := (.leaf [2,3,9,17,11,0] [5,7,8,16,10] 0 0)
noncomputable def l623 : Cert := (.leaf [2,3,9,17,11,0] [5,7,8,16,10] 0 1)
noncomputable def l624 : Cert := (.leaf [2,3,9,17,11] [5,7,8,16,10,12,0,4] 0 0)
noncomputable def l625 : Cert := (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12] 0 0)
noncomputable def l626 : Cert := (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12] 0 1)
noncomputable def l649 : Cert := (.leaf [2,3,9,10,11,0] [5,7,8,16] 0 0)
noncomputable def l650 : Cert := (.leaf [2,3,9,10,11,0] [5,7,8,16] 0 1)
noncomputable def l665 : Cert := (.leaf [2,3,9,10,1] [5,7,8,16,12,0,4] 0 0)
noncomputable def l666 : Cert := (.leaf [2,3,9,10] [5,7,8,16,12,0,4] 2 0)
noncomputable def l667 : Cert := (.leaf [2,3,9,10,17] [5,7,8,16,12,0,4] 3 0)
noncomputable def l670 : Cert := (.leaf [2,3,9,10,13] [5,7,8,16,12,0,4] 0 0)
noncomputable def l671 : Cert := (.leaf [2,3,9,10,14] [5,7,8,16,12,0,4] 0 0)
noncomputable def l736 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,4] 0 0)
noncomputable def l737 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1] 0 0)
noncomputable def l738 : Cert := (.leaf [2,3,11,0] [5,6,7,9,10,12,1] 0 1)
noncomputable def l739 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1] 0 1)
noncomputable def l740 : Cert := (.leaf [2,3,11,0] [5,7,8,9,10,12,1] 0 2)
noncomputable def l741 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1] 0 2)
noncomputable def l742 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1] 0 3)
noncomputable def l743 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1] 0 4)
noncomputable def l744 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,15] 0 1)
noncomputable def l745 : Cert := (.leaf [2,3,11,0] [5,7,8,16,10,12,1] 0 3)
noncomputable def l746 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,17] 0 3)
noncomputable def l754 : Cert := (.leaf [2,3,11,12,1] [5,7,9,0,4] 0 0)
noncomputable def l755 : Cert := (.leaf [2,3,11,0] [5,7,9,4] 0 0)
noncomputable def l756 : Cert := (.leaf [2,3,11,0] [5,6,7,9] 0 1)
noncomputable def l757 : Cert := (.leaf [2,3,11,0] [5,7,8,9] 0 2)
noncomputable def l758 : Cert := (.leaf [2,3,11,0] [5,7,9,15] 0 1)
noncomputable def l759 : Cert := (.leaf [2,3,11,0] [5,7,9,16] 0 2)
noncomputable def l760 : Cert := (.leaf [2,3,11,0] [5,7,9,10] 0 0)
noncomputable def l761 : Cert := (.leaf [2,3,11,0] [5,7,9,10] 0 1)
noncomputable def l762 : Cert := (.leaf [2,3,11,0] [5,7,9,10] 0 2)
noncomputable def l763 : Cert := (.leaf [2,3,11,0] [5,7,9,10,17] 0 3)
noncomputable def l765 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12] 0 0)
noncomputable def l766 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12] 0 1)
noncomputable def l767 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12] 0 2)
noncomputable def l768 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,17] 0 3)
noncomputable def l769 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13] 0 5)
noncomputable def l770 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,4] 0 0)
noncomputable def l771 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13] 0 0)
noncomputable def l772 : Cert := (.leaf [2,3,11,0] [5,6,7,9,10,12,1,13] 0 1)
noncomputable def l773 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13] 0 1)
noncomputable def l774 : Cert := (.leaf [2,3,11,0] [5,7,8,9,10,12,1,13] 0 2)
noncomputable def l775 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13] 0 2)
noncomputable def l776 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13] 0 3)
noncomputable def l777 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13] 0 4)
noncomputable def l778 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,15] 0 1)
noncomputable def l779 : Cert := (.leaf [2,3,11,0] [5,7,8,16,10,12,1,13] 0 3)
noncomputable def l780 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,17] 0 3)
noncomputable def l781 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,14] 0 5)
noncomputable def l782 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,14,4] 0 0)
noncomputable def l783 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,14] 0 0)
noncomputable def l784 : Cert := (.leaf [2,3,11,0] [5,6,7,9,10,12,1,13,14] 0 1)
noncomputable def l785 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,14] 0 1)
noncomputable def l786 : Cert := (.leaf [2,3,11,0] [5,7,8,9,10,12,1,13,14] 0 2)
noncomputable def l787 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,14] 0 2)
noncomputable def l788 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,14] 0 3)
noncomputable def l789 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,14] 0 4)
noncomputable def l790 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,14] 0 6)
noncomputable def l791 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,14,15] 0 1)
noncomputable def l792 : Cert := (.leaf [2,3,11,0] [5,7,8,16,10,12,1,13,14] 0 3)
noncomputable def l793 : Cert := (.leaf [2,3,11,0] [5,7,9,10,12,1,13,14,17] 0 3)
noncomputable def l808 : Cert := (.leaf [2,3,11,12,1] [5,7,9,10,13,14,0,4] 0 0)
noncomputable def l809 : Cert := (.leaf [2,3,11,12,1] [5,7,9,10,14,0,4] 0 0)
noncomputable def l820 : Cert := (.leaf [2,4,6,15,8,16,10,1] [5,7,9,17,11,12] 0 4)
noncomputable def l821 : Cert := (.leaf [2,4,6,15,8,16,10,13] [5,7,9,17,11,0,1] 0 5)
noncomputable def l822 : Cert := (.leaf [2,4,6,15,8,16,10,13] [5,7,9,17,11,0,1,3] 0 0)
noncomputable def l823 : Cert := (.leaf [2,4,6,15,8,16,10,13] [5,7,9,17,11,0,1] 0 4)
noncomputable def l824 : Cert := (.leaf [2,4,6,15,8,16,10,13] [5,7,9,17,11,0,1,14] 0 4)
noncomputable def l849 : Cert := (.leaf [2,4,6,15,8,16,10,14] [5,7,9,17,11,0,1,13] 0 5)
noncomputable def l850 : Cert := (.leaf [2,4,6,15,8,16,10,14] [5,7,9,17,11,0,1,13,3] 0 0)
noncomputable def l851 : Cert := (.leaf [2,4,6,15,8,16,10,14] [5,7,9,17,11,0,1,13] 0 4)
noncomputable def l857 : Cert := (.leaf [2,4,6,15,8,9] [5,7,17,10,12,1,13,14,3] 0 0)
noncomputable def l884 : Cert := (.leaf [2,3,17,11,0] [5,7,9,10] 0 0)
noncomputable def l885 : Cert := (.leaf [2,3,17,11,0] [5,7,9,10] 0 1)
noncomputable def l886 : Cert := (.leaf [2,3,17,11,0] [5,7,9,10] 0 2)
noncomputable def l888 : Cert := (.leaf [2,3,17,11,0] [5,7,9,10,12] 0 0)
noncomputable def l889 : Cert := (.leaf [2,3,17,11,0] [5,7,9,10,12] 0 1)
noncomputable def l890 : Cert := (.leaf [2,3,17,11,0] [5,7,9,10,12] 0 2)
noncomputable def l915 : Cert := (.leaf [2,3,17,11,0] [5,7,8,16] 0 0)
noncomputable def l916 : Cert := (.leaf [2,3,17,11,0] [5,7,8,16] 0 1)
noncomputable def l938 : Cert := (.leaf [2,3,17,10] [5,7,8,16,12,0,4] 2 0)
noncomputable def l1040 : Cert := (.leaf [2,4,8,9,10,11,0] [5,6,15] 0 0)
noncomputable def l1041 : Cert := (.leaf [2,4,15,7,9,10,11,0] [5,6] 0 0)
noncomputable def l1042 : Cert := (.leaf [2,4,15,7,9,17,11,0] [5,6,8,16,10,12,1,13,14,3] 0 0)
noncomputable def l1055 : Cert := (.leaf [2,4,1] [5,7,9,10,11,0] 0 3)
noncomputable def l1056 : Cert := (.leaf [2,3,4] [5,7,9,10,11,0] 1 3)
noncomputable def l1057 : Cert := (.leaf [2,4,12,1] [5,7,9,10,11,0] 0 3)
noncomputable def l1058 : Cert := (.leaf [2,4,13] [5,7,9,10,11,0] 0 3)
noncomputable def l1059 : Cert := (.leaf [2,4,14] [5,7,9,10,11,0] 0 3)
noncomputable def l1060 : Cert := (.leaf [2,4,6,1] [5,7,9,10,11,0] 0 3)
noncomputable def l1061 : Cert := (.leaf [2,3,4,6] [5,7,9,10,11,0] 1 3)
noncomputable def l1062 : Cert := (.leaf [2,4,6,12,1] [5,7,9,10,11,0] 0 3)
noncomputable def l1063 : Cert := (.leaf [2,4,6,13] [5,7,9,10,11,0] 0 3)
noncomputable def l1064 : Cert := (.leaf [2,4,6,14] [5,7,9,10,11,0] 0 3)
noncomputable def l1065 : Cert := (.leaf [2,4,6,15,8,1] [5,7,9,10,11,0] 0 3)
noncomputable def l1066 : Cert := (.leaf [2,3,4,6,15,8] [5,7,9,10,11,0] 1 3)
noncomputable def l1067 : Cert := (.leaf [2,4,6,15,8,12,1] [5,7,9,10,11,0] 0 3)
noncomputable def l1068 : Cert := (.leaf [2,4,6,15,8,13] [5,7,9,10,11,0] 0 3)
noncomputable def l1069 : Cert := (.leaf [2,4,6,15,8,14] [5,7,9,10,11,0] 0 3)
noncomputable def l1070 : Cert := (.leaf [2,4,6,15,1] [5,7,9,10,11,0] 0 3)
noncomputable def l1071 : Cert := (.leaf [2,3,4,6,15] [5,7,9,10,11,0] 1 3)
noncomputable def l1072 : Cert := (.leaf [2,4,6,15,12,1] [5,7,9,10,11,0] 0 3)
noncomputable def l1073 : Cert := (.leaf [2,4,6,15,13] [5,7,9,10,11,0] 0 3)
noncomputable def l1074 : Cert := (.leaf [2,4,6,15,14] [5,7,9,10,11,0] 0 3)
noncomputable def l1082 : Cert := (.leaf [2,4,10,11,0] [5,7,8,16] 0 0)
noncomputable def l1083 : Cert := (.leaf [2,4,6,10,11,0] [5,7,8,16] 0 0)
noncomputable def l1084 : Cert := (.leaf [2,4,6,15,10,11,0] [5,7,8,16] 0 0)
noncomputable def l1087 : Cert := (.leaf [2,4,16,10,11,0] [5,6,15] 0 0)
noncomputable def l1091 : Cert := (.leaf [2,4,6,15,16,10,11,0] [5,7,8] 0 0)
noncomputable def l1092 : Cert := (.leaf [2,4,6,15,16,10,11,0] [5,7,8] 0 1)
noncomputable def l1093 : Cert := (.leaf [2,4,6,15,16,9,17,11,0] [5,7,8,10,12,1,13,14,3] 0 0)
noncomputable def l1099 : Cert := (.leaf [2,4,6,10,11,0] [5,7,8,16] 0 1)
noncomputable def l1100 : Cert := (.leaf [2,4,6,15,10,11,0] [5,7,8,16] 0 1)
noncomputable def l1101 : Cert := (.leaf [2,4,15,7,9,17,11,0] [5,6,16,10,12,1,13,14,3] 0 0)
noncomputable def l1110 : Cert := (.leaf [2,4,1] [5,7,9,10,12,0] 0 4)
noncomputable def l1111 : Cert := (.leaf [2,3,4] [5,7,9,10,12,0] 1 4)
noncomputable def l1112 : Cert := (.leaf [2,4,13] [5,7,9,10,12,0] 0 4)
noncomputable def l1113 : Cert := (.leaf [2,4,14] [5,7,9,10,12,0] 0 4)
noncomputable def l1114 : Cert := (.leaf [2,4,6,1] [5,7,9,10,12,0] 0 4)
noncomputable def l1115 : Cert := (.leaf [2,3,4,6] [5,7,9,10,12,0] 1 4)
noncomputable def l1116 : Cert := (.leaf [2,4,6,13] [5,7,9,10,12,0] 0 4)
noncomputable def l1117 : Cert := (.leaf [2,4,6,14] [5,7,9,10,12,0] 0 4)
noncomputable def l1118 : Cert := (.leaf [2,4,6,15,8,1] [5,7,9,10,12,0] 0 4)
noncomputable def l1119 : Cert := (.leaf [2,3,4,6,15,8] [5,7,9,10,12,0] 1 4)
noncomputable def l1120 : Cert := (.leaf [2,4,6,15,8,13] [5,7,9,10,12,0] 0 4)
noncomputable def l1121 : Cert := (.leaf [2,4,6,15,8,14] [5,7,9,10,12,0] 0 4)
noncomputable def l1126 : Cert := (.leaf [2,4,6,15,1] [5,7,9,10,12,0] 0 4)
noncomputable def l1127 : Cert := (.leaf [2,3,4,6,15] [5,7,9,10,12,0] 1 4)
noncomputable def l1128 : Cert := (.leaf [2,4,6,15,13] [5,7,9,10,12,0] 0 4)
noncomputable def l1129 : Cert := (.leaf [2,4,6,15,14] [5,7,9,10,12,0] 0 4)
noncomputable def l1139 : Cert := (.leaf [2,4,6,15,16,10,11,0] [5,7,8,12,1,13,14,3] 0 0)
noncomputable def l1192 : Cert := (.leaf [2,4,1] [5,7,8,16,10,11,0] 0 3)
noncomputable def l1193 : Cert := (.leaf [2,3,4] [5,7,8,16,10,11,0] 1 3)
noncomputable def l1194 : Cert := (.leaf [2,4,10,12,1] [5,7,9,17,11,0,16] 0 2)
noncomputable def l1195 : Cert := (.leaf [2,4,12,1] [5,7,8,16,10,11,0] 0 3)
noncomputable def l1196 : Cert := (.leaf [2,4,13] [5,7,8,16,10,11,0] 0 3)
noncomputable def l1197 : Cert := (.leaf [2,4,14] [5,7,8,16,10,11,0] 0 3)
noncomputable def l1198 : Cert := (.leaf [2,4,6,1] [5,7,8,16,10,11,0] 0 3)
noncomputable def l1199 : Cert := (.leaf [2,3,4,6] [5,7,8,16,10,11,0] 1 3)
noncomputable def l1200 : Cert := (.leaf [2,4,6,10,12,1] [5,7,9,17,11,0,16] 0 2)
noncomputable def l1201 : Cert := (.leaf [2,4,6,12,1] [5,7,8,16,10,11,0] 0 3)
noncomputable def l1202 : Cert := (.leaf [2,4,6,13] [5,7,8,16,10,11,0] 0 3)
noncomputable def l1203 : Cert := (.leaf [2,4,6,14] [5,7,8,16,10,11,0] 0 3)
noncomputable def l1210 : Cert := (.leaf [2,4,6,15,1] [5,7,8,16,10,11,0] 0 3)
noncomputable def l1211 : Cert := (.leaf [2,3,4,6,15] [5,7,8,16,10,11,0] 1 3)
noncomputable def l1212 : Cert := (.leaf [2,4,6,15,10,12,1] [5,7,9,17,11,0,16] 0 2)
noncomputable def l1213 : Cert := (.leaf [2,4,6,15,12,1] [5,7,8,16,10,11,0] 0 3)
noncomputable def l1214 : Cert := (.leaf [2,4,6,15,13] [5,7,8,16,10,11,0] 0 3)
noncomputable def l1215 : Cert := (.leaf [2,4,6,15,14] [5,7,8,16,10,11,0] 0 3)
noncomputable def d15 : Cert := (.split 11 1 l63 (.split 11 2 (.leaf [2,4,6,7,9,10,11] [5,0,1,13,14,3] 0 0) (.split 11 3 l64 (.split 11 4 (.leaf [2,4,6,7,9,10,11] [5,0,1,13,14,3] 1 0) (.split 11 5 l65 (.split 11 6 (.leaf [2,4,6,7,9,10,11] [5,0,1,13,14,3] 2 0) (.split 11 7 l66 (.split 11 8 (.leaf [2,4,6,7,8,9,10,11] [5,0,1,13,14,3] 4 0) (.split 11 9 l67 (.split 11 10 (.leaf [2,4,6,7,9,10,11] [5,0,1,13,14,3] 5 0) (.split 11 13 l68 (.split 11 14 l69 (.split 11 15 (.leaf [2,4,6,7,9,10,11,15] [5,0,1,13,14,3] 3 0) (.split 11 16 (.leaf [2,4,6,7,8,16,10,11] [5,0,1,13,14,3] 5 0) (.split 11 17 l70 (.dead 11))))))))))))))))
noncomputable def d52 : Cert := (.split 1 0 l236 (.split 1 3 l237 (.split 1 4 l152 (.split 1 5 l153 (.split 1 6 l154 (.split 1 7 l155 (.split 1 8 l156 (.split 1 9 l157 (.split 1 10 l158 (.split 1 11 l159 (.split 1 12 l160 (.split 1 14 l238 (.split 1 15 l161 (.split 1 16 l162 (.split 1 17 l163 (.dead 1))))))))))))))))
noncomputable def d68 : Cert := (.split 13 0 l255 (.split 13 1 l190 (.split 13 3 l256 (.split 13 4 l191 (.split 13 5 l192 (.split 13 6 l193 (.split 13 7 l194 (.split 13 8 l195 (.split 13 9 l196 (.split 13 10 l197 (.split 13 11 l198 (.split 13 12 l199 (.split 13 15 l200 (.split 13 16 l201 (.split 13 17 l202 (.dead 13))))))))))))))))
noncomputable def d72 : Cert := (.split 12 2 l71 (.split 12 3 l232 (.split 12 4 l72 (.split 12 5 l185 (.split 12 6 l73 (.split 12 7 l186 (.split 12 8 l74 (.split 12 9 l187 (.split 12 10 l75 (.split 12 11 l188 (.split 12 13 d52 (.split 12 14 d68 (.split 12 15 l76 (.split 12 16 l77 (.split 12 17 l189 (.dead 12))))))))))))))))
noncomputable def d104 : Cert := (.split 1 0 l236 (.split 1 3 l237 (.split 1 4 l152 (.split 1 5 l153 (.split 1 6 l154 (.split 1 7 l155 (.split 1 8 l156 (.split 1 9 l157 (.split 1 10 l158 (.split 1 11 l159 (.split 1 12 l160 (.split 1 14 l238 (.split 1 15 l161 (.split 1 16 l162 (.split 1 17 l163 (.dead 1))))))))))))))))
noncomputable def d120 : Cert := (.split 13 0 l255 (.split 13 1 l190 (.split 13 3 l256 (.split 13 4 l191 (.split 13 5 l192 (.split 13 6 l193 (.split 13 7 l194 (.split 13 8 l195 (.split 13 9 l196 (.split 13 10 l197 (.split 13 11 l198 (.split 13 12 l199 (.split 13 15 l200 (.split 13 16 l201 (.split 13 17 l202 (.dead 13))))))))))))))))
noncomputable def d124 : Cert := (.split 12 2 l71 (.split 12 3 l232 (.split 12 4 l72 (.split 12 5 l185 (.split 12 6 l73 (.split 12 7 l186 (.split 12 8 l74 (.split 12 9 l187 (.split 12 10 l75 (.split 12 11 l188 (.split 12 13 d104 (.split 12 14 d120 (.split 12 15 l76 (.split 12 16 l77 (.split 12 17 l189 (.dead 12))))))))))))))))
noncomputable def d130 : Cert := (.split 9 0 l226 (.split 9 1 l49 (.split 9 2 d72 (.split 9 3 l50 (.split 9 4 l170 (.split 9 5 l51 (.split 9 6 l171 (.split 9 7 l52 (.split 9 8 l172 (.split 9 11 d124 (.split 9 12 l53 (.split 9 13 l54 (.split 9 14 l55 (.split 9 15 l173 (.split 9 16 l174 (.dead 9))))))))))))))))
noncomputable def d157 : Cert := (.split 9 0 l226 (.split 9 1 l49 (.split 9 2 (.leaf [2,4,6,15,8,9] [5,7,17,11,0,1,13,14] 0 4) (.split 9 3 l50 (.split 9 4 l170 (.split 9 5 l51 (.split 9 6 l171 (.split 9 7 l52 (.split 9 8 l172 (.split 9 11 (.leaf [2,4,6,15,8,9,11] [5,7,17,10,12,0,1,13,14] 0 5) (.split 9 12 l53 (.split 9 13 l54 (.split 9 14 l55 (.split 9 15 l173 (.split 9 16 l174 (.dead 9))))))))))))))))
noncomputable def d158 : Cert := (.split 7 0 (.leaf [2,4,6,15,8,9,10,11] [5,7,0,1,13,14,3] 0 2) (.split 7 1 l34 (.split 7 2 d130 (.split 7 3 l35 (.split 7 4 (.leaf [2,3,0] [5,7,4] 0 0) (.split 7 5 l36 (.split 7 6 (.leaf [2,3,0] [5,6,7] 0 1) (.split 7 10 l37 (.split 7 11 (.leaf [2,4,6,15,8,9,17] [5,7,11,0,1,13,14] 0 3) (.split 7 12 l38 (.split 7 13 l39 (.split 7 14 l40 (.split 7 15 (.leaf [2,3,0] [5,7,15] 0 1) (.split 7 16 l41 (.split 7 17 d157 (.dead 7))))))))))))))))
noncomputable def d171 : Cert := (.split 17 0 (.leaf [2,4,6,15,8,16,10,11] [5,7,9,17,0,1,13,14,3] 0 4) (.split 17 1 l93 (.split 17 2 d158 (.split 17 3 l94 (.split 17 4 (.leaf [2,3,0] [5,7,9,17,4] 0 0) (.split 17 5 l95 (.split 17 6 (.leaf [2,3,0] [5,6,7,9,17] 0 1) (.split 17 7 l96 (.split 17 8 (.leaf [2,3,0] [5,7,8,9,17] 0 2) (.split 17 9 l97 (.split 17 12 l98 (.split 17 13 l99 (.split 17 14 l100 (.split 17 15 (.leaf [2,3,0] [5,7,9,17,15] 0 1) (.split 17 16 (.leaf [2,3,0] [5,7,9,17,16] 0 2) (.dead 17))))))))))))))))
noncomputable def d186 : Cert := (.split 14 0 d171 (.split 14 1 (.leaf [2,3,0] [5,7,9,10,12,1,13,14] 0 5) (.split 14 4 (.leaf [2,3,0] [5,7,9,10,12,1,13,14,4] 0 0) (.split 14 5 (.leaf [2,3,0] [5,7,9,10,12,1,13,14] 0 0) (.split 14 6 (.leaf [2,3,0] [5,6,7,9,10,12,1,13,14] 0 1) (.split 14 7 (.leaf [2,3,0] [5,7,9,10,12,1,13,14] 0 1) (.split 14 8 (.leaf [2,3,0] [5,7,8,9,10,12,1,13,14] 0 2) (.split 14 9 (.leaf [2,3,0] [5,7,9,10,12,1,13,14] 0 2) (.split 14 10 (.leaf [2,3,0] [5,7,9,10,12,1,13,14] 0 3) (.split 14 11 (.leaf [2,3,0] [5,7,9,10,11,12,1,13,14] 0 4) (.split 14 12 (.leaf [2,3,0] [5,7,9,10,12,1,13,14] 0 4) (.split 14 13 (.leaf [2,3,0] [5,7,9,10,12,1,13,14] 0 6) (.split 14 15 (.leaf [2,3,0] [5,7,9,10,12,1,13,14,15] 0 1) (.split 14 16 (.leaf [2,3,0] [5,7,8,16,10,12,1,13,14] 0 3) (.split 14 17 (.leaf [2,3,0] [5,7,9,10,12,1,13,14,17] 0 3) (.dead 14))))))))))))))))
noncomputable def d200 : Cert := (.split 11 1 l63 (.split 11 2 d186 (.split 11 3 l64 (.split 11 4 (.leaf [2,3,0] [5,7,9,10,11,4] 0 0) (.split 11 5 l65 (.split 11 6 (.leaf [2,3,0] [5,6,7,9,10,11] 0 1) (.split 11 7 l66 (.split 11 8 (.leaf [2,3,0] [5,7,8,9,10,11] 0 2) (.split 11 9 l67 (.split 11 10 (.leaf [2,3,0] [5,7,9,10,11] 0 3) (.split 11 13 l68 (.split 11 14 l69 (.split 11 15 (.leaf [2,3,0] [5,7,9,10,11,15] 0 1) (.split 11 16 (.leaf [2,3,0] [5,7,8,16,10,11] 0 3) (.split 11 17 l70 (.dead 11))))))))))))))))
noncomputable def d220 : Cert := (.split 12 2 l71 (.split 12 3 l232 (.split 12 4 l72 (.split 12 5 l277 (.split 12 6 l73 (.split 12 7 (.leaf [2,3,7,9,10,12] [5,6,15,8,16,1,13,14,0] 2 5) (.split 12 8 l74 (.split 12 9 (.leaf [2,3,7,9,10,12] [5,6,15,8,16,1,13,14,0] 3 5) (.split 12 10 l75 (.split 12 11 (.leaf [2,3,7,9,10,11,12] [5,6,15,8,16,1,13,14,0] 5 5) (.split 12 13 l244 (.split 12 14 l259 (.split 12 15 l76 (.split 12 16 l77 (.split 12 17 (.leaf [2,3,7,9,10,12,17] [5,6,15,8,16,1,13,14,0] 4 5) (.dead 12))))))))))))))))
noncomputable def d254 : Cert := (.split 8 0 l42 (.split 8 1 l336 (.split 8 2 l43 (.split 8 3 (.leaf [2,3,4,6,15,8] [5,7,9,10,11,0,1,13,14] 1 5) (.split 8 4 l44 (.split 8 5 l273 (.split 8 6 l45 (.split 8 7 l337 (.split 8 10 l338 (.split 8 11 l46 (.split 8 12 l339 (.split 8 13 (.leaf [2,3,7,9,10,12,1] [5,6,15,8,13,14,0,4] 0 0) (.split 8 14 (.leaf [2,3,7,9,10,12,1] [5,6,15,8,14,0,4] 0 0) (.split 8 15 l47 (.split 8 17 l48 (.dead 8))))))))))))))))
noncomputable def d256 : Cert := (.split 15 0 l78 (.split 15 1 (.leaf [2,3,7,8,16] [5,6,15,1,13,14,0] 2 3) (.split 15 2 l79 (.split 15 3 (.leaf [2,3,4,6,15] [5,7,9,10,11,0,1,13,14] 1 5) (.split 15 4 l80 (.split 15 5 l297 (.split 15 6 l81 (.split 15 9 l82 (.split 15 10 l333 (.split 15 11 l83 (.split 15 12 l334 (.split 15 13 (.leaf [2,3,7,9,10,12,1] [5,6,15,13,14,0,4] 0 0) (.split 15 14 (.leaf [2,3,7,9,10,12,1] [5,6,15,14,0,4] 0 0) (.split 15 16 d254 (.split 15 17 l84 (.dead 15))))))))))))))))
noncomputable def d274 : Cert := (.split 10 0 l56 (.split 10 1 l345 (.split 10 2 l57 (.split 10 3 l231 (.split 10 4 l58 (.split 10 5 l275 (.split 10 6 l59 (.split 10 7 l346 (.split 10 8 l60 (.split 10 9 l347 (.split 10 13 (.leaf [2,3,7,9,17,11,12,1] [5,6,15,8,16,10,13,14,0,4] 0 0) (.split 10 14 (.leaf [2,3,7,9,17,11,12,1] [5,6,15,8,16,10,14,0,4] 0 0) (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l348 (.dead 10))))))))))))))))
noncomputable def d279 : Cert := (.split 16 0 l85 (.split 16 1 d220 (.split 16 2 l86 (.split 16 3 l234 (.split 16 4 l87 (.split 16 5 l298 (.split 16 6 l88 (.split 16 7 d256 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 d274 (.split 16 13 (.leaf [2,3,7,9,10,12,1] [5,6,15,8,16,13,14,0,4] 0 0) (.split 16 14 (.leaf [2,3,7,9,10,12,1] [5,6,15,8,16,14,0,4] 0 0) (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d300 : Cert := (.split 12 2 l71 (.split 12 3 (.leaf [2,3,4,6,15,8,16,10,12] [5,7,9,17,11,0,1,13,14] 1 1) (.split 12 4 l72 (.split 12 5 l277 (.split 12 6 l73 (.split 12 7 (.leaf [2,4,6,15,8,16,1] [5,7,9,10,12] 0 1) (.split 12 8 l74 (.split 12 9 l365 (.split 12 10 l75 (.split 12 11 l366 (.split 12 13 l244 (.split 12 14 l259 (.split 12 15 l76 (.split 12 16 l77 (.split 12 17 l367 (.dead 12))))))))))))))))
noncomputable def d334 : Cert := (.split 8 0 l42 (.split 8 1 l336 (.split 8 2 l43 (.split 8 3 (.leaf [2,3,4,6,15,8] [5,7,9,10,12,1,13,14] 1 1) (.split 8 4 l44 (.split 8 5 l273 (.split 8 6 l45 (.split 8 7 l337 (.split 8 10 l338 (.split 8 11 l46 (.split 8 12 l339 (.split 8 13 l373 (.split 8 14 l374 (.split 8 15 l47 (.split 8 17 l48 (.dead 8))))))))))))))))
noncomputable def d336 : Cert := (.split 15 0 l78 (.split 15 1 l370 (.split 15 2 l79 (.split 15 3 (.leaf [2,3,4,6,15] [5,7,9,10,12,1,13,14] 1 1) (.split 15 4 l80 (.split 15 5 l297 (.split 15 6 l81 (.split 15 9 l82 (.split 15 10 l333 (.split 15 11 l83 (.split 15 12 l334 (.split 15 13 (.leaf [2,4,6,15,13] [5,7,8,16] 0 1) (.split 15 14 (.leaf [2,4,6,15,14] [5,7,8,16] 0 1) (.split 15 16 d334 (.split 15 17 l84 (.dead 15))))))))))))))))
noncomputable def d354 : Cert := (.split 10 0 l56 (.split 10 1 l345 (.split 10 2 l57 (.split 10 3 (.leaf [2,3,4,6,15,8,16,10] [5,7,9,17,11,0,1,13,14] 1 1) (.split 10 4 l58 (.split 10 5 l275 (.split 10 6 l59 (.split 10 7 l346 (.split 10 8 l60 (.split 10 9 l347 (.split 10 13 l375 (.split 10 14 l376 (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l348 (.dead 10))))))))))))))))
noncomputable def d370 : Cert := (.split 1 0 l377 (.split 1 3 l378 (.split 1 4 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,4] 0 0) (.split 1 5 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1] 0 0) (.split 1 6 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1] 0 1) (.split 1 7 (.leaf [2,4,6,15,8,16,13] [5,7,9,10,12,1] 0 1) (.split 1 8 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1] 0 3) (.split 1 9 l380 (.split 1 10 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1] 0 5) (.split 1 11 l381 (.split 1 12 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1] 0 6) (.split 1 14 (.leaf [2,4,6,15,8,16,13] [5,7,9,10,12,1,14] 0 1) (.split 1 15 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1] 0 2) (.split 1 16 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1] 0 4) (.split 1 17 l383 (.dead 1))))))))))))))))
noncomputable def d386 : Cert := (.split 13 0 l427 (.split 13 1 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13] 0 7) (.split 13 3 l428 (.split 13 4 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,4] 0 0) (.split 13 5 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13] 0 0) (.split 13 6 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13] 0 1) (.split 13 7 (.leaf [2,4,6,15,8,16,14] [5,7,9,10,12,1,13] 0 1) (.split 13 8 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13] 0 3) (.split 13 9 l430 (.split 13 10 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13] 0 5) (.split 13 11 l431 (.split 13 12 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13] 0 6) (.split 13 15 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13] 0 2) (.split 13 16 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13] 0 4) (.split 13 17 l432 (.dead 13))))))))))))))))
noncomputable def d389 : Cert := (.split 16 0 l85 (.split 16 1 d300 (.split 16 2 l86 (.split 16 3 (.leaf [2,3,4,6,15,8,16] [5,7,9,10,12,1,13,14] 1 1) (.split 16 4 l87 (.split 16 5 l298 (.split 16 6 l88 (.split 16 7 d336 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 d354 (.split 16 13 d370 (.split 16 14 d386 (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d411 : Cert := (.split 11 1 l63 (.split 11 2 l276 (.split 11 3 l64 (.split 11 4 (.leaf [2,3,7,8,16,10,12,0] [5,6,15,1,13,14,9,17,11,4] 0 0) (.split 11 5 l65 (.split 11 6 (.leaf [2,3,7,8,16,10,12,0] [5,6,15,1,13,14,9,17,11] 0 1) (.split 11 7 l66 (.split 11 8 (.leaf [2,4,6,15,1] [5,7,8,9,10,11] 0 2) (.split 11 9 l67 (.split 11 10 (.leaf [2,4,6,15,1] [5,7,9,10,11] 0 3) (.split 11 13 l68 (.split 11 14 l69 (.split 11 15 (.leaf [2,3,7,8,16,10,12,0] [5,6,15,1,13,14,9,17,11] 0 2) (.split 11 16 (.leaf [2,4,6,15,1] [5,7,8,16,10,11] 0 3) (.split 11 17 l70 (.dead 11))))))))))))))))
noncomputable def d433 : Cert := (.split 16 0 l85 (.split 16 1 (.leaf [2,3,7,8,16,1] [5,6,15,10,11,0,4] 0 0) (.split 16 2 l86 (.split 16 3 l450 (.split 16 4 l87 (.split 16 5 l298 (.split 16 6 l88 (.split 16 7 l333 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 (.leaf [2,3,7,8,16,12,1] [5,6,15,10,11,0,4] 0 0) (.split 16 13 (.leaf [2,3,7,8,16,13] [5,6,15,10,11,0,4] 0 0) (.split 16 14 (.leaf [2,3,7,8,16,14] [5,6,15,10,11,0,4] 0 0) (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d450 : Cert := (.split 10 0 l56 (.split 10 1 (.leaf [2,3,7,9,10,1] [5,6,15,12,0,4] 0 0) (.split 10 2 l57 (.split 10 3 l445 (.split 10 4 l58 (.split 10 5 l275 (.split 10 6 l59 (.split 10 7 (.leaf [2,3,7,9,10] [5,6,15,12,0,4] 2 0) (.split 10 8 l60 (.split 10 9 (.leaf [2,3,7,9,10] [5,6,15,12,0,4] 3 0) (.split 10 13 (.leaf [2,3,7,9,10,13] [5,6,15,12,0,4] 0 0) (.split 10 14 (.leaf [2,3,7,9,10,14] [5,6,15,12,0,4] 0 0) (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 (.leaf [2,3,7,9,10,17] [5,6,15,12,0,4] 4 0) (.dead 10))))))))))))))))
noncomputable def d468 : Cert := (.split 8 0 l42 (.split 8 1 l336 (.split 8 2 l43 (.split 8 3 (.leaf [2,3,4,6,15,8] [5,7,9,10,12,1,13,14] 1 2) (.split 8 4 l44 (.split 8 5 l273 (.split 8 6 l45 (.split 8 7 l337 (.split 8 10 l338 (.split 8 11 l46 (.split 8 12 l339 (.split 8 13 l373 (.split 8 14 l374 (.split 8 15 l47 (.split 8 17 l48 (.dead 8))))))))))))))))
noncomputable def d470 : Cert := (.split 15 0 l78 (.split 15 1 d411 (.split 15 2 l79 (.split 15 3 (.leaf [2,3,4,6,15] [5,7,9,10,12,1,13,14] 1 2) (.split 15 4 l80 (.split 15 5 l297 (.split 15 6 l81 (.split 15 9 l82 (.split 15 10 d433 (.split 15 11 l83 (.split 15 12 d450 (.split 15 13 (.leaf [2,3,7,8,16,10,12,1] [5,6,15,13,14,9,17,11,0,4] 0 0) (.split 15 14 (.leaf [2,3,7,8,16,10,12,1] [5,6,15,14,9,17,11,0,4] 0 0) (.split 15 16 d468 (.split 15 17 l84 (.dead 15))))))))))))))))
noncomputable def d487 : Cert := (.split 4 0 l13 (.split 4 1 (.leaf [2,4,1] [5,6,7] 0 1) (.split 4 2 l14 (.split 4 3 (.leaf [2,3,4] [5,7,9,10,12,1,13,14] 1 2) (.split 4 7 l15 (.split 4 8 (.leaf [2,4,8,9,10,11,0] [5,6,7] 0 1) (.split 4 9 l16 (.split 4 10 (.leaf [2,4,10,11,0] [5,6,7] 0 1) (.split 4 11 l17 (.split 4 12 (.leaf [2,4,12,0] [5,6,7] 0 1) (.split 4 13 (.leaf [2,4,13] [5,6,7] 0 1) (.split 4 14 (.leaf [2,4,14] [5,6,7] 0 1) (.split 4 15 (.leaf [2,4,15,8,9,10,11,0] [5,6,7] 0 1) (.split 4 16 (.leaf [2,4,16,10,11,0] [5,6,7] 0 1) (.split 4 17 l18 (.dead 4))))))))))))))))
noncomputable def d508 : Cert := (.split 6 0 l28 (.split 6 1 (.leaf [2,3,7,15] [5,6,1,13,14,9,10,12] 2 2) (.split 6 2 l29 (.split 6 3 (.leaf [2,3,4,6] [5,7,9,10,12,1,13,14] 1 2) (.split 6 4 l30 (.split 6 5 (.leaf [2,3,7,9,10,11,0] [5,6] 0 0) (.split 6 8 (.leaf [2,3,7,15] [5,6,8,9,10,11,0,4] 2 0) (.split 6 9 l31 (.split 6 10 (.leaf [2,3,7,15] [5,6,10,11,0,4] 2 0) (.split 6 11 l32 (.split 6 12 (.leaf [2,3,7,15] [5,6,12,0,4] 2 0) (.split 6 13 (.leaf [2,3,7,8,16,10,12,1] [5,6,13,14,9,17,11,0,4] 0 0) (.split 6 14 (.leaf [2,3,7,8,16,10,12,1] [5,6,14,9,17,11,0,4] 0 0) (.split 6 16 (.leaf [2,3,7,15] [5,6,16,10,11,0,4] 2 0) (.split 6 17 l33 (.dead 6))))))))))))))))
noncomputable def d511 : Cert := (.split 7 0 (.leaf [2,3,7,0] [5,6,15,8,9,10,12,1,13,14] 0 4) (.split 7 1 l34 (.split 7 2 (.leaf [2,3,7] [5,6,15,8,9,10,11,0,4] 0 0) (.split 7 3 l35 (.split 7 4 d470 (.split 7 5 l36 (.split 7 6 d487 (.split 7 10 l37 (.split 7 11 (.leaf [2,3,7,11,0] [5,6,15,8,9,10,12,1,13,14] 0 4) (.split 7 12 l38 (.split 7 13 l39 (.split 7 14 l40 (.split 7 15 d508 (.split 7 16 l41 (.split 7 17 (.leaf [2,3,7,17,11,0] [5,6,15,8,9,10,12,1,13,14] 0 4) (.dead 7))))))))))))))))
noncomputable def d529 : Cert := (.split 11 1 l63 (.split 11 2 l276 (.split 11 3 l64 (.split 11 4 (.leaf [2,3,7,9,10,12,0] [5,6,15,8,16,1,13,14,11,4] 0 0) (.split 11 5 l65 (.split 11 6 (.leaf [2,3,7,9,10,12,0] [5,6,15,8,16,1,13,14,11] 0 1) (.split 11 7 l66 (.split 11 8 (.leaf [2,3,7,9,10,12,0] [5,6,15,8,16,1,13,14,11] 0 3) (.split 11 9 l67 (.split 11 10 l363 (.split 11 13 l68 (.split 11 14 l69 (.split 11 15 (.leaf [2,3,7,9,10,12,0] [5,6,15,8,16,1,13,14,11] 0 2) (.split 11 16 (.leaf [2,3,7,9,10,12,0] [5,6,15,8,16,1,13,14,11] 0 4) (.split 11 17 l70 (.dead 11))))))))))))))))
noncomputable def d563 : Cert := (.split 8 0 l42 (.split 8 1 l336 (.split 8 2 l43 (.split 8 3 (.leaf [2,3,4,6,15,8] [5,7,9,10,11,0,1,13,14] 1 4) (.split 8 4 l44 (.split 8 5 l273 (.split 8 6 l45 (.split 8 7 l337 (.split 8 10 l338 (.split 8 11 l46 (.split 8 12 l339 (.split 8 13 (.leaf [2,3,7,9,10,12,1] [5,6,15,8,13,14,11,0,4] 0 0) (.split 8 14 (.leaf [2,3,7,9,10,12,1] [5,6,15,8,14,11,0,4] 0 0) (.split 8 15 l47 (.split 8 17 l48 (.dead 8))))))))))))))))
noncomputable def d565 : Cert := (.split 15 0 l78 (.split 15 1 l370 (.split 15 2 l79 (.split 15 3 (.leaf [2,3,4,6,15] [5,7,9,10,11,0,1,13,14] 1 4) (.split 15 4 l80 (.split 15 5 l297 (.split 15 6 l81 (.split 15 9 l82 (.split 15 10 l333 (.split 15 11 l83 (.split 15 12 l334 (.split 15 13 (.leaf [2,3,7,9,10,12,1] [5,6,15,13,14,11,0,4] 0 0) (.split 15 14 (.leaf [2,3,7,9,10,12,1] [5,6,15,14,11,0,4] 0 0) (.split 15 16 d563 (.split 15 17 l84 (.dead 15))))))))))))))))
noncomputable def d583 : Cert := (.split 10 0 l56 (.split 10 1 l345 (.split 10 2 l57 (.split 10 3 l553 (.split 10 4 l58 (.split 10 5 l275 (.split 10 6 l59 (.split 10 7 l346 (.split 10 8 l60 (.split 10 9 l347 (.split 10 13 l375 (.split 10 14 l376 (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l348 (.dead 10))))))))))))))))
noncomputable def d588 : Cert := (.split 16 0 l85 (.split 16 1 d529 (.split 16 2 l86 (.split 16 3 l558 (.split 16 4 l87 (.split 16 5 l298 (.split 16 6 l88 (.split 16 7 d565 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 d583 (.split 16 13 (.leaf [2,3,7,9,10,12,1] [5,6,15,8,16,13,14,11,0,4] 0 0) (.split 16 14 (.leaf [2,3,7,9,10,12,1] [5,6,15,8,16,14,11,0,4] 0 0) (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d609 : Cert := (.split 11 1 l63 (.split 11 2 l276 (.split 11 3 l64 (.split 11 4 (.leaf [2,3,7,9,10,12,0] [5,6,15,8,16,1,13,14,17,11,4] 0 0) (.split 11 5 l65 (.split 11 6 (.leaf [2,3,7,9,10,12,0] [5,6,15,8,16,1,13,14,17,11] 0 1) (.split 11 7 l66 (.split 11 8 (.leaf [2,3,7,9,10,12,0] [5,6,15,8,16,1,13,14,17,11] 0 3) (.split 11 9 l67 (.split 11 10 l363 (.split 11 13 l68 (.split 11 14 l69 (.split 11 15 (.leaf [2,3,7,9,10,12,0] [5,6,15,8,16,1,13,14,17,11] 0 2) (.split 11 16 (.leaf [2,3,7,9,10,12,0] [5,6,15,8,16,1,13,14,17,11] 0 4) (.split 11 17 l70 (.dead 11))))))))))))))))
noncomputable def d643 : Cert := (.split 8 0 l42 (.split 8 1 l336 (.split 8 2 l43 (.split 8 3 (.leaf [2,3,4,6,15,8] [5,7,9,10,12,1,13,14,17] 1 3) (.split 8 4 l44 (.split 8 5 l273 (.split 8 6 l45 (.split 8 7 l337 (.split 8 10 l338 (.split 8 11 l46 (.split 8 12 l339 (.split 8 13 (.leaf [2,3,7,9,10,12,1] [5,6,15,8,13,14,17,11,0,4] 0 0) (.split 8 14 (.leaf [2,3,7,9,10,12,1] [5,6,15,8,14,17,11,0,4] 0 0) (.split 8 15 l47 (.split 8 17 l48 (.dead 8))))))))))))))))
noncomputable def d645 : Cert := (.split 15 0 l78 (.split 15 1 l370 (.split 15 2 l79 (.split 15 3 (.leaf [2,3,4,6,15] [5,7,9,10,12,1,13,14,17] 1 3) (.split 15 4 l80 (.split 15 5 l297 (.split 15 6 l81 (.split 15 9 l82 (.split 15 10 l333 (.split 15 11 l83 (.split 15 12 l334 (.split 15 13 (.leaf [2,3,7,9,10,12,1] [5,6,15,13,14,17,11,0,4] 0 0) (.split 15 14 (.leaf [2,3,7,9,10,12,1] [5,6,15,14,17,11,0,4] 0 0) (.split 15 16 d643 (.split 15 17 l84 (.dead 15))))))))))))))))
noncomputable def d663 : Cert := (.split 10 0 l56 (.split 10 1 l345 (.split 10 2 l57 (.split 10 3 l580 (.split 10 4 l58 (.split 10 5 l275 (.split 10 6 l59 (.split 10 7 l346 (.split 10 8 l60 (.split 10 9 l347 (.split 10 13 l375 (.split 10 14 l376 (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l348 (.dead 10))))))))))))))))
noncomputable def d668 : Cert := (.split 16 0 l85 (.split 16 1 d609 (.split 16 2 l86 (.split 16 3 l585 (.split 16 4 l87 (.split 16 5 l298 (.split 16 6 l88 (.split 16 7 d645 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 d663 (.split 16 13 (.leaf [2,3,7,9,10,12,1] [5,6,15,8,16,13,14,17,11,0,4] 0 0) (.split 16 14 (.leaf [2,3,7,9,10,12,1] [5,6,15,8,16,14,17,11,0,4] 0 0) (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d669 : Cert := (.split 14 0 d279 (.split 14 1 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,14] 0 7) (.split 14 4 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,14,4] 0 0) (.split 14 5 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,14] 0 0) (.split 14 6 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,14] 0 1) (.split 14 7 d389 (.split 14 8 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,14] 0 3) (.split 14 9 d511 (.split 14 10 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,14] 0 5) (.split 14 11 d588 (.split 14 12 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,14] 0 6) (.split 14 13 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,14] 0 8) (.split 14 15 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,14] 0 2) (.split 14 16 (.leaf [2,3,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,14] 0 4) (.split 14 17 d668 (.dead 14))))))))))))))))
noncomputable def d689 : Cert := (.split 12 2 l71 (.split 12 3 l232 (.split 12 4 l72 (.split 12 5 l625 (.split 12 6 l73 (.split 12 7 l626 (.split 12 8 l74 (.split 12 9 l365 (.split 12 10 l75 (.split 12 11 l366 (.split 12 13 l244 (.split 12 14 l259 (.split 12 15 l76 (.split 12 16 l77 (.split 12 17 l367 (.dead 12))))))))))))))))
noncomputable def d713 : Cert := (.split 10 0 l56 (.split 10 1 l665 (.split 10 2 l57 (.split 10 3 l231 (.split 10 4 l58 (.split 10 5 l622 (.split 10 6 l59 (.split 10 7 l623 (.split 10 8 l60 (.split 10 9 l666 (.split 10 13 (.leaf [2,3,9,17,11,12,1] [5,7,8,16,10,13,14,0,4] 0 0) (.split 10 14 (.leaf [2,3,9,17,11,12,1] [5,7,8,16,10,14,0,4] 0 0) (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l667 (.dead 10))))))))))))))))
noncomputable def d718 : Cert := (.split 16 0 l85 (.split 16 1 d689 (.split 16 2 l86 (.split 16 3 l234 (.split 16 4 l87 (.split 16 5 l649 (.split 16 6 l88 (.split 16 7 l650 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 d713 (.split 16 13 (.leaf [2,3,9,10,12,1] [5,7,8,16,13,14,0,4] 0 0) (.split 16 14 (.leaf [2,3,9,10,12,1] [5,7,8,16,14,0,4] 0 0) (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d741 : Cert := (.split 12 2 l71 (.split 12 3 (.leaf [2,3,4,6,15,8,16,10,12] [5,7,9,17,11,0,1,13,14] 1 2) (.split 12 4 l72 (.split 12 5 l625 (.split 12 6 l73 (.split 12 7 l626 (.split 12 8 l74 (.split 12 9 l365 (.split 12 10 l75 (.split 12 11 l366 (.split 12 13 l244 (.split 12 14 l259 (.split 12 15 l76 (.split 12 16 l77 (.split 12 17 l367 (.dead 12))))))))))))))))
noncomputable def d765 : Cert := (.split 10 0 l56 (.split 10 1 l665 (.split 10 2 l57 (.split 10 3 l445 (.split 10 4 l58 (.split 10 5 l622 (.split 10 6 l59 (.split 10 7 l623 (.split 10 8 l60 (.split 10 9 l666 (.split 10 13 l670 (.split 10 14 l671 (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l667 (.dead 10))))))))))))))))
noncomputable def d781 : Cert := (.split 1 0 l377 (.split 1 3 l378 (.split 1 4 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,4] 0 0) (.split 1 5 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1] 0 0) (.split 1 6 (.leaf [2,3,9,17,11,0] [5,6,7,8,16,10,12,1] 0 1) (.split 1 7 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1] 0 1) (.split 1 8 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1] 0 2) (.split 1 9 l380 (.split 1 10 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1] 0 4) (.split 1 11 l381 (.split 1 12 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1] 0 5) (.split 1 14 (.leaf [2,4,6,15,8,16,13] [5,7,9,10,12,1,14] 0 2) (.split 1 15 (.leaf [2,3,9,17,11,0] [5,6,15,8,16,10,12,1] 0 2) (.split 1 16 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1] 0 3) (.split 1 17 l383 (.dead 1))))))))))))))))
noncomputable def d797 : Cert := (.split 13 0 l427 (.split 13 1 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13] 0 6) (.split 13 3 l428 (.split 13 4 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13,4] 0 0) (.split 13 5 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13] 0 0) (.split 13 6 (.leaf [2,3,9,17,11,0] [5,6,7,8,16,10,12,1,13] 0 1) (.split 13 7 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13] 0 1) (.split 13 8 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13] 0 2) (.split 13 9 l430 (.split 13 10 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13] 0 4) (.split 13 11 l431 (.split 13 12 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13] 0 5) (.split 13 15 (.leaf [2,3,9,17,11,0] [5,6,15,8,16,10,12,1,13] 0 2) (.split 13 16 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13] 0 3) (.split 13 17 l432 (.dead 13))))))))))))))))
noncomputable def d800 : Cert := (.split 16 0 l85 (.split 16 1 d741 (.split 16 2 l86 (.split 16 3 l450 (.split 16 4 l87 (.split 16 5 l649 (.split 16 6 l88 (.split 16 7 l650 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 d765 (.split 16 13 d781 (.split 16 14 d797 (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d818 : Cert := (.split 11 1 l63 (.split 11 2 l624 (.split 11 3 l64 (.split 11 4 (.leaf [2,3,9,10,12,0] [5,7,8,16,1,13,14,11,4] 0 0) (.split 11 5 l65 (.split 11 6 (.leaf [2,3,9,10,12,0] [5,6,7,8,16,1,13,14,11] 0 1) (.split 11 7 l66 (.split 11 8 (.leaf [2,3,9,10,12,0] [5,7,8,16,1,13,14,11] 0 2) (.split 11 9 l67 (.split 11 10 l363 (.split 11 13 l68 (.split 11 14 l69 (.split 11 15 (.leaf [2,3,9,10,12,0] [5,6,15,8,16,1,13,14,11] 0 2) (.split 11 16 (.leaf [2,3,9,10,12,0] [5,7,8,16,1,13,14,11] 0 3) (.split 11 17 l70 (.dead 11))))))))))))))))
noncomputable def d842 : Cert := (.split 10 0 l56 (.split 10 1 l665 (.split 10 2 l57 (.split 10 3 l553 (.split 10 4 l58 (.split 10 5 l622 (.split 10 6 l59 (.split 10 7 l623 (.split 10 8 l60 (.split 10 9 l666 (.split 10 13 l670 (.split 10 14 l671 (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l667 (.dead 10))))))))))))))))
noncomputable def d847 : Cert := (.split 16 0 l85 (.split 16 1 d818 (.split 16 2 l86 (.split 16 3 l558 (.split 16 4 l87 (.split 16 5 l649 (.split 16 6 l88 (.split 16 7 l650 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 d842 (.split 16 13 (.leaf [2,3,9,10,12,1] [5,7,8,16,13,14,11,0,4] 0 0) (.split 16 14 (.leaf [2,3,9,10,12,1] [5,7,8,16,14,11,0,4] 0 0) (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d868 : Cert := (.split 11 1 l63 (.split 11 2 l624 (.split 11 3 l64 (.split 11 4 (.leaf [2,3,9,10,12,0] [5,7,8,16,1,13,14,17,11,4] 0 0) (.split 11 5 l65 (.split 11 6 (.leaf [2,3,9,10,12,0] [5,6,7,8,16,1,13,14,17,11] 0 1) (.split 11 7 l66 (.split 11 8 (.leaf [2,3,9,10,12,0] [5,7,8,16,1,13,14,17,11] 0 2) (.split 11 9 l67 (.split 11 10 l363 (.split 11 13 l68 (.split 11 14 l69 (.split 11 15 (.leaf [2,3,9,10,12,0] [5,6,15,8,16,1,13,14,17,11] 0 2) (.split 11 16 (.leaf [2,3,9,10,12,0] [5,7,8,16,1,13,14,17,11] 0 3) (.split 11 17 l70 (.dead 11))))))))))))))))
noncomputable def d892 : Cert := (.split 10 0 l56 (.split 10 1 l665 (.split 10 2 l57 (.split 10 3 l580 (.split 10 4 l58 (.split 10 5 l622 (.split 10 6 l59 (.split 10 7 l623 (.split 10 8 l60 (.split 10 9 l666 (.split 10 13 l670 (.split 10 14 l671 (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l667 (.dead 10))))))))))))))))
noncomputable def d897 : Cert := (.split 16 0 l85 (.split 16 1 d868 (.split 16 2 l86 (.split 16 3 l585 (.split 16 4 l87 (.split 16 5 l649 (.split 16 6 l88 (.split 16 7 l650 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 d892 (.split 16 13 (.leaf [2,3,9,10,12,1] [5,7,8,16,13,14,17,11,0,4] 0 0) (.split 16 14 (.leaf [2,3,9,10,12,1] [5,7,8,16,14,17,11,0,4] 0 0) (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d898 : Cert := (.split 14 0 d718 (.split 14 1 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13,14] 0 6) (.split 14 4 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13,14,4] 0 0) (.split 14 5 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13,14] 0 0) (.split 14 6 (.leaf [2,3,9,17,11,0] [5,6,7,8,16,10,12,1,13,14] 0 1) (.split 14 7 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13,14] 0 1) (.split 14 8 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13,14] 0 2) (.split 14 9 d800 (.split 14 10 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13,14] 0 4) (.split 14 11 d847 (.split 14 12 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13,14] 0 5) (.split 14 13 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13,14] 0 7) (.split 14 15 (.leaf [2,3,9,17,11,0] [5,6,15,8,16,10,12,1,13,14] 0 2) (.split 14 16 (.leaf [2,3,9,17,11,0] [5,7,8,16,10,12,1,13,14] 0 3) (.split 14 17 d897 (.dead 14))))))))))))))))
noncomputable def d911 : Cert := (.split 7 0 (.leaf [2,3,9,10,12,1] [5,7,0,4] 0 0) (.split 7 1 l34 (.split 7 2 d898 (.split 7 3 l35 (.split 7 4 (.leaf [2,3,9,10,11,0] [5,7,4] 0 0) (.split 7 5 l36 (.split 7 6 (.leaf [2,3,9,10,11,0] [5,6,7] 0 1) (.split 7 10 l37 (.split 7 11 (.leaf [2,3,9,10,12,1] [5,7,11,0,4] 0 0) (.split 7 12 l38 (.split 7 13 l39 (.split 7 14 l40 (.split 7 15 (.leaf [2,3,9,10,11,0] [5,7,15] 0 1) (.split 7 16 l41 (.split 7 17 (.leaf [2,3,9,10,12,1] [5,7,17,11,0,4] 0 0) (.dead 7))))))))))))))))
noncomputable def d935 : Cert := (.split 12 2 l71 (.split 12 3 l232 (.split 12 4 l72 (.split 12 5 l765 (.split 12 6 l73 (.split 12 7 l766 (.split 12 8 l74 (.split 12 9 l767 (.split 12 10 l75 (.split 12 11 (.leaf [2,3,11,12] [5,7,9,10,1,13,14,0] 2 4) (.split 12 13 l242 (.split 12 14 l253 (.split 12 15 l76 (.split 12 16 l77 (.split 12 17 l768 (.dead 12))))))))))))))))
noncomputable def d949 : Cert := (.split 10 0 l56 (.split 10 1 d935 (.split 10 2 l57 (.split 10 3 l231 (.split 10 4 l58 (.split 10 5 l760 (.split 10 6 l59 (.split 10 7 l761 (.split 10 8 l60 (.split 10 9 l762 (.split 10 13 l808 (.split 10 14 l809 (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l763 (.dead 10))))))))))))))))
noncomputable def d974 : Cert := (.split 12 2 l71 (.split 12 3 l554 (.split 12 4 l72 (.split 12 5 l765 (.split 12 6 l73 (.split 12 7 l766 (.split 12 8 l74 (.split 12 9 l767 (.split 12 10 l75 (.split 12 11 l820 (.split 12 13 l242 (.split 12 14 l253 (.split 12 15 l76 (.split 12 16 l77 (.split 12 17 l768 (.dead 12))))))))))))))))
noncomputable def d998 : Cert := (.split 1 0 l821 (.split 1 3 l822 (.split 1 4 l736 (.split 1 5 l737 (.split 1 6 l738 (.split 1 7 l739 (.split 1 8 l740 (.split 1 9 l741 (.split 1 10 l742 (.split 1 11 l823 (.split 1 12 l743 (.split 1 14 l824 (.split 1 15 l744 (.split 1 16 l745 (.split 1 17 l746 (.dead 1))))))))))))))))
noncomputable def d1014 : Cert := (.split 13 0 l849 (.split 13 1 l769 (.split 13 3 l850 (.split 13 4 l770 (.split 13 5 l771 (.split 13 6 l772 (.split 13 7 l773 (.split 13 8 l774 (.split 13 9 l775 (.split 13 10 l776 (.split 13 11 l851 (.split 13 12 l777 (.split 13 15 l778 (.split 13 16 l779 (.split 13 17 l780 (.dead 13))))))))))))))))
noncomputable def d1018 : Cert := (.split 10 0 l56 (.split 10 1 d974 (.split 10 2 l57 (.split 10 3 l553 (.split 10 4 l58 (.split 10 5 l760 (.split 10 6 l59 (.split 10 7 l761 (.split 10 8 l60 (.split 10 9 l762 (.split 10 13 d998 (.split 10 14 d1014 (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l763 (.dead 10))))))))))))))))
noncomputable def d1024 : Cert := (.split 14 0 d949 (.split 14 1 l781 (.split 14 4 l782 (.split 14 5 l783 (.split 14 6 l784 (.split 14 7 l785 (.split 14 8 l786 (.split 14 9 l787 (.split 14 10 l788 (.split 14 11 d1018 (.split 14 12 l789 (.split 14 13 l790 (.split 14 15 l791 (.split 14 16 l792 (.split 14 17 l793 (.dead 14))))))))))))))))
noncomputable def d1047 : Cert := (.split 12 2 l71 (.split 12 3 l232 (.split 12 4 l72 (.split 12 5 l765 (.split 12 6 l73 (.split 12 7 l766 (.split 12 8 l74 (.split 12 9 l767 (.split 12 10 l75 (.split 12 11 l820 (.split 12 13 l242 (.split 12 14 l253 (.split 12 15 l76 (.split 12 16 l77 (.split 12 17 l768 (.dead 12))))))))))))))))
noncomputable def d1061 : Cert := (.split 10 0 l56 (.split 10 1 d1047 (.split 10 2 l57 (.split 10 3 l231 (.split 10 4 l58 (.split 10 5 l760 (.split 10 6 l59 (.split 10 7 l761 (.split 10 8 l60 (.split 10 9 l762 (.split 10 13 l808 (.split 10 14 l809 (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l763 (.dead 10))))))))))))))))
noncomputable def d1086 : Cert := (.split 12 2 l71 (.split 12 3 l554 (.split 12 4 l72 (.split 12 5 l765 (.split 12 6 l73 (.split 12 7 l766 (.split 12 8 l74 (.split 12 9 l767 (.split 12 10 l75 (.split 12 11 l820 (.split 12 13 l242 (.split 12 14 l253 (.split 12 15 l76 (.split 12 16 l77 (.split 12 17 l768 (.dead 12))))))))))))))))
noncomputable def d1110 : Cert := (.split 1 0 l821 (.split 1 3 l822 (.split 1 4 l736 (.split 1 5 l737 (.split 1 6 l738 (.split 1 7 l739 (.split 1 8 l740 (.split 1 9 l741 (.split 1 10 l742 (.split 1 11 l823 (.split 1 12 l743 (.split 1 14 l824 (.split 1 15 l744 (.split 1 16 l745 (.split 1 17 l746 (.dead 1))))))))))))))))
noncomputable def d1126 : Cert := (.split 13 0 l849 (.split 13 1 l769 (.split 13 3 l850 (.split 13 4 l770 (.split 13 5 l771 (.split 13 6 l772 (.split 13 7 l773 (.split 13 8 l774 (.split 13 9 l775 (.split 13 10 l776 (.split 13 11 l851 (.split 13 12 l777 (.split 13 15 l778 (.split 13 16 l779 (.split 13 17 l780 (.dead 13))))))))))))))))
noncomputable def d1130 : Cert := (.split 10 0 l56 (.split 10 1 d1086 (.split 10 2 l57 (.split 10 3 l553 (.split 10 4 l58 (.split 10 5 l760 (.split 10 6 l59 (.split 10 7 l761 (.split 10 8 l60 (.split 10 9 l762 (.split 10 13 d1110 (.split 10 14 d1126 (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l763 (.dead 10))))))))))))))))
noncomputable def d1136 : Cert := (.split 14 0 d1061 (.split 14 1 l781 (.split 14 4 l782 (.split 14 5 l783 (.split 14 6 l784 (.split 14 7 l785 (.split 14 8 l786 (.split 14 9 l787 (.split 14 10 l788 (.split 14 11 d1130 (.split 14 12 l789 (.split 14 13 l790 (.split 14 15 l791 (.split 14 16 l792 (.split 14 17 l793 (.dead 14))))))))))))))))
noncomputable def d1142 : Cert := (.split 9 0 l754 (.split 9 1 l49 (.split 9 2 d1024 (.split 9 3 l50 (.split 9 4 l755 (.split 9 5 l51 (.split 9 6 l756 (.split 9 7 l52 (.split 9 8 l757 (.split 9 11 d1136 (.split 9 12 l53 (.split 9 13 l54 (.split 9 14 l55 (.split 9 15 l758 (.split 9 16 l759 (.dead 9))))))))))))))))
noncomputable def d1169 : Cert := (.split 9 0 l754 (.split 9 1 l49 (.split 9 2 l857 (.split 9 3 l50 (.split 9 4 l755 (.split 9 5 l51 (.split 9 6 l756 (.split 9 7 l52 (.split 9 8 l757 (.split 9 11 (.leaf [2,4,6,15,8,9,11,0] [5,7,17,10,12,1,13,14,3] 0 0) (.split 9 12 l53 (.split 9 13 l54 (.split 9 14 l55 (.split 9 15 l758 (.split 9 16 l759 (.dead 9))))))))))))))))
noncomputable def d1170 : Cert := (.split 7 0 (.leaf [2,3,11,12,1] [5,7,0,4] 0 0) (.split 7 1 l34 (.split 7 2 d1142 (.split 7 3 l35 (.split 7 4 (.leaf [2,3,11,0] [5,7,4] 0 0) (.split 7 5 l36 (.split 7 6 (.leaf [2,3,11,0] [5,6,7] 0 1) (.split 7 10 l37 (.split 7 11 (.leaf [2,4,6,15,8,9,17] [5,7,11,0,1,13,14,3] 0 0) (.split 7 12 l38 (.split 7 13 l39 (.split 7 14 l40 (.split 7 15 (.leaf [2,3,11,0] [5,7,15] 0 1) (.split 7 16 l41 (.split 7 17 d1169 (.dead 7))))))))))))))))
noncomputable def d1183 : Cert := (.split 17 0 (.leaf [2,3,11,12,1] [5,7,9,17,0,4] 0 0) (.split 17 1 l93 (.split 17 2 d1170 (.split 17 3 l94 (.split 17 4 (.leaf [2,3,11,0] [5,7,9,17,4] 0 0) (.split 17 5 l95 (.split 17 6 (.leaf [2,3,11,0] [5,6,7,9,17] 0 1) (.split 17 7 l96 (.split 17 8 (.leaf [2,3,11,0] [5,7,8,9,17] 0 2) (.split 17 9 l97 (.split 17 12 l98 (.split 17 13 l99 (.split 17 14 l100 (.split 17 15 (.leaf [2,3,11,0] [5,7,9,17,15] 0 1) (.split 17 16 (.leaf [2,3,11,0] [5,7,9,17,16] 0 2) (.dead 17))))))))))))))))
noncomputable def d1209 : Cert := (.split 12 2 l71 (.split 12 3 l232 (.split 12 4 l72 (.split 12 5 l888 (.split 12 6 l73 (.split 12 7 l889 (.split 12 8 l74 (.split 12 9 l890 (.split 12 10 l75 (.split 12 11 l820 (.split 12 13 l242 (.split 12 14 l253 (.split 12 15 l76 (.split 12 16 l77 (.split 12 17 (.leaf [2,3,17,11,12] [5,7,9,10,1,13,14,0] 2 4) (.dead 12))))))))))))))))
noncomputable def d1237 : Cert := (.split 16 0 l85 (.split 16 1 l362 (.split 16 2 l86 (.split 16 3 l234 (.split 16 4 l87 (.split 16 5 l915 (.split 16 6 l88 (.split 16 7 l916 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 l938 (.split 16 13 (.leaf [2,3,17,10,12,1] [5,7,8,16,13,14,0,4] 0 0) (.split 16 14 (.leaf [2,3,17,10,12,1] [5,7,8,16,14,0,4] 0 0) (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d1238 : Cert := (.split 10 0 l56 (.split 10 1 d1209 (.split 10 2 l57 (.split 10 3 l231 (.split 10 4 l58 (.split 10 5 l884 (.split 10 6 l59 (.split 10 7 l885 (.split 10 8 l60 (.split 10 9 l886 (.split 10 13 (.leaf [2,3,17,11,12,1] [5,7,9,10,13,14,0,4] 0 0) (.split 10 14 (.leaf [2,3,17,11,12,1] [5,7,9,10,14,0,4] 0 0) (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 d1237 (.dead 10))))))))))))))))
noncomputable def d1263 : Cert := (.split 11 1 l63 (.split 11 2 (.leaf [2,3,17,11] [5,7,9,10,12,0,4] 0 0) (.split 11 3 l64 (.split 11 4 (.leaf [2,3,17,10,12,0] [5,7,8,16,1,13,14,11,4] 0 0) (.split 11 5 l65 (.split 11 6 (.leaf [2,3,17,10,12,0] [5,6,7,8,16,1,13,14,11] 0 1) (.split 11 7 l66 (.split 11 8 (.leaf [2,3,17,10,12,0] [5,7,8,16,1,13,14,11] 0 2) (.split 11 9 l67 (.split 11 10 l363 (.split 11 13 l68 (.split 11 14 l69 (.split 11 15 (.leaf [2,3,17,10,12,0] [5,6,15,8,16,1,13,14,11] 0 2) (.split 11 16 (.leaf [2,3,17,10,12,0] [5,7,8,16,1,13,14,11] 0 3) (.split 11 17 l70 (.dead 11))))))))))))))))
noncomputable def d1287 : Cert := (.split 10 0 l56 (.split 10 1 (.leaf [2,4,6,15,8,16,12,0] [5,7,9,10,1,13,14,3] 0 0) (.split 10 2 l57 (.split 10 3 l553 (.split 10 4 l58 (.split 10 5 l884 (.split 10 6 l59 (.split 10 7 l885 (.split 10 8 l60 (.split 10 9 l886 (.split 10 13 (.leaf [2,4,6,15,8,16,12,0] [5,7,9,10,13,14,3] 0 0) (.split 10 14 (.leaf [2,4,6,15,8,16,12,0] [5,7,9,10,14,3] 0 0) (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 l938 (.dead 10))))))))))))))))
noncomputable def d1292 : Cert := (.split 16 0 l85 (.split 16 1 d1263 (.split 16 2 l86 (.split 16 3 l558 (.split 16 4 l87 (.split 16 5 l915 (.split 16 6 l88 (.split 16 7 l916 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 d1287 (.split 16 13 (.leaf [2,3,17,10,12,1] [5,7,8,16,13,14,11,0,4] 0 0) (.split 16 14 (.leaf [2,3,17,10,12,1] [5,7,8,16,14,11,0,4] 0 0) (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d1313 : Cert := (.split 12 2 l71 (.split 12 3 (.leaf [2,3,4,6,15,8,16,10,12] [5,7,9,17,11,0,1,13,14] 1 3) (.split 12 4 l72 (.split 12 5 l888 (.split 12 6 l73 (.split 12 7 l889 (.split 12 8 l74 (.split 12 9 l890 (.split 12 10 l75 (.split 12 11 l820 (.split 12 13 l242 (.split 12 14 l253 (.split 12 15 l76 (.split 12 16 l77 (.split 12 17 (.leaf [2,4,6,15,8,16,10,1] [5,7,9,17,11,12] 0 3) (.dead 12))))))))))))))))
noncomputable def d1337 : Cert := (.split 1 0 l821 (.split 1 3 l822 (.split 1 4 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,4] 0 0) (.split 1 5 (.leaf [2,3,17,11,0] [5,7,9,10,12,1] 0 0) (.split 1 6 (.leaf [2,3,17,11,0] [5,6,7,9,10,12,1] 0 1) (.split 1 7 (.leaf [2,3,17,11,0] [5,7,9,10,12,1] 0 1) (.split 1 8 (.leaf [2,3,17,11,0] [5,7,8,9,10,12,1] 0 2) (.split 1 9 (.leaf [2,3,17,11,0] [5,7,9,10,12,1] 0 2) (.split 1 10 (.leaf [2,3,17,11,0] [5,7,9,10,12,1] 0 3) (.split 1 11 l823 (.split 1 12 (.leaf [2,3,17,11,0] [5,7,9,10,12,1] 0 4) (.split 1 14 (.leaf [2,4,6,15,8,16,10,13] [5,7,9,17,11,0,1,14] 0 3) (.split 1 15 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,15] 0 1) (.split 1 16 (.leaf [2,3,17,11,0] [5,7,8,16,10,12,1] 0 3) (.split 1 17 (.leaf [2,4,6,15,8,16,10,13] [5,7,9,17,11,0,1] 0 3) (.dead 1))))))))))))))))
noncomputable def d1353 : Cert := (.split 13 0 l849 (.split 13 1 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13] 0 5) (.split 13 3 l850 (.split 13 4 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13,4] 0 0) (.split 13 5 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13] 0 0) (.split 13 6 (.leaf [2,3,17,11,0] [5,6,7,9,10,12,1,13] 0 1) (.split 13 7 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13] 0 1) (.split 13 8 (.leaf [2,3,17,11,0] [5,7,8,9,10,12,1,13] 0 2) (.split 13 9 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13] 0 2) (.split 13 10 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13] 0 3) (.split 13 11 l851 (.split 13 12 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13] 0 4) (.split 13 15 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13,15] 0 1) (.split 13 16 (.leaf [2,3,17,11,0] [5,7,8,16,10,12,1,13] 0 3) (.split 13 17 (.leaf [2,4,6,15,8,16,10,14] [5,7,9,17,11,0,1,13] 0 3) (.dead 13))))))))))))))))
noncomputable def d1371 : Cert := (.split 16 0 l85 (.split 16 1 l362 (.split 16 2 l86 (.split 16 3 l585 (.split 16 4 l87 (.split 16 5 l915 (.split 16 6 l88 (.split 16 7 l916 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 l938 (.split 16 13 (.leaf [2,4,6,15,8,16,13] [5,7,9,10,17] 0 3) (.split 16 14 (.leaf [2,4,6,15,8,16,14] [5,7,9,10,17] 0 3) (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d1372 : Cert := (.split 10 0 l56 (.split 10 1 d1313 (.split 10 2 l57 (.split 10 3 l580 (.split 10 4 l58 (.split 10 5 l884 (.split 10 6 l59 (.split 10 7 l885 (.split 10 8 l60 (.split 10 9 l886 (.split 10 13 d1337 (.split 10 14 d1353 (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 d1371 (.dead 10))))))))))))))))
noncomputable def d1373 : Cert := (.split 14 0 d1238 (.split 14 1 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13,14] 0 5) (.split 14 4 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13,14,4] 0 0) (.split 14 5 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13,14] 0 0) (.split 14 6 (.leaf [2,3,17,11,0] [5,6,7,9,10,12,1,13,14] 0 1) (.split 14 7 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13,14] 0 1) (.split 14 8 (.leaf [2,3,17,11,0] [5,7,8,9,10,12,1,13,14] 0 2) (.split 14 9 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13,14] 0 2) (.split 14 10 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13,14] 0 3) (.split 14 11 d1292 (.split 14 12 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13,14] 0 4) (.split 14 13 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13,14] 0 6) (.split 14 15 (.leaf [2,3,17,11,0] [5,7,9,10,12,1,13,14,15] 0 1) (.split 14 16 (.leaf [2,3,17,11,0] [5,7,8,16,10,12,1,13,14] 0 3) (.split 14 17 d1372 (.dead 14))))))))))))))))
noncomputable def d1386 : Cert := (.split 7 0 (.leaf [2,3,17,10,12,1] [5,7,0,4] 0 0) (.split 7 1 l34 (.split 7 2 d1373 (.split 7 3 l35 (.split 7 4 (.leaf [2,3,17,11,0] [5,7,4] 0 0) (.split 7 5 l36 (.split 7 6 (.leaf [2,3,17,11,0] [5,6,7] 0 1) (.split 7 10 l37 (.split 7 11 (.leaf [2,3,17,10,12,1] [5,7,11,0,4] 0 0) (.split 7 12 l38 (.split 7 13 l39 (.split 7 14 l40 (.split 7 15 (.leaf [2,3,17,11,0] [5,7,15] 0 1) (.split 7 16 l41 (.split 7 17 l857 (.dead 7))))))))))))))))
noncomputable def d1399 : Cert := (.split 9 0 (.leaf [2,3,17,10,12,1] [5,7,9,0,4] 0 0) (.split 9 1 l49 (.split 9 2 d1386 (.split 9 3 l50 (.split 9 4 (.leaf [2,3,17,11,0] [5,7,9,4] 0 0) (.split 9 5 l51 (.split 9 6 (.leaf [2,3,17,11,0] [5,6,7,9] 0 1) (.split 9 7 l52 (.split 9 8 (.leaf [2,3,17,11,0] [5,7,8,9] 0 2) (.split 9 11 (.leaf [2,3,17,10,12,1] [5,7,9,11,0,4] 0 0) (.split 9 12 l53 (.split 9 13 l54 (.split 9 14 l55 (.split 9 15 (.leaf [2,3,17,11,0] [5,7,9,15] 0 1) (.split 9 16 (.leaf [2,3,17,11,0] [5,7,9,16] 0 2) (.dead 9))))))))))))))))
noncomputable def d1400 : Cert := (.split 3 0 d200 (.split 3 1 (.leaf [2,3,1] [5,7,9,10,11,0,4] 0 0) (.split 3 2 (.leaf [2,3] [5,7,9,10,11,0,4] 0 0) (.split 3 6 (.leaf [2,3,6,15,8,16,10,12,1] [5,7,9,17,11,0,4] 0 0) (.split 3 7 d669 (.split 3 8 (.leaf [2,3,8,16,10,12,1] [5,7,9,17,11,0,4] 0 0) (.split 3 9 d911 (.split 3 10 (.leaf [2,3,10,12,1] [5,7,9,17,11,0,4] 0 0) (.split 3 11 d1183 (.split 3 12 (.leaf [2,3,12,1] [5,7,9,10,11,0,4] 0 0) (.split 3 13 (.leaf [2,3,13] [5,7,9,10,11,0,4] 0 0) (.split 3 14 (.leaf [2,3,14] [5,7,9,10,11,0,4] 0 0) (.split 3 15 (.leaf [2,3,15,8,16,10,12,1] [5,7,9,17,11,0,4] 0 0) (.split 3 16 (.leaf [2,3,16,10,12,1] [5,7,9,17,11,0,4] 0 0) (.split 3 17 d1399 (.dead 3))))))))))))))))
noncomputable def d1413 : Cert := (.split 2 0 (.leaf [2,0] [5,7,9,10,12,1,13,14,3] 0 0) (.split 2 1 (.leaf [2,1] [5,7,9,10,11,0,4] 0 0) (.split 2 5 d1400 (.split 2 6 (.leaf [2,6,15,8,16,10,12,1] [5,7,9,17,11,0,4] 0 0) (.split 2 7 (.leaf [2,7,9,17,11,0] [5,6,15,8,16,10,12,1,13,14,3] 0 0) (.split 2 8 (.leaf [2,8,16,10,12,1] [5,7,9,17,11,0,4] 0 0) (.split 2 9 (.leaf [2,9,17,11,0] [5,7,8,16,10,12,1,13,14,3] 0 0) (.split 2 10 (.leaf [2,10,12,1] [5,7,9,17,11,0,4] 0 0) (.split 2 11 (.leaf [2,11,0] [5,7,9,10,12,1,13,14,3] 0 0) (.split 2 12 (.leaf [2,12,1] [5,7,9,10,11,0,4] 0 0) (.split 2 13 (.leaf [2,13] [5,7,9,10,11,0,4] 0 0) (.split 2 14 (.leaf [2,14] [5,7,9,10,11,0,4] 0 0) (.split 2 15 (.leaf [2,15,8,16,10,12,1] [5,7,9,17,11,0,4] 0 0) (.split 2 16 (.leaf [2,16,10,12,1] [5,7,9,17,11,0,4] 0 0) (.split 2 17 (.leaf [2,17,11,0] [5,7,9,10,12,1,13,14,3] 0 0) (.dead 2))))))))))))))))
noncomputable def d1430 : Cert := (.split 4 0 l13 (.split 4 1 (.leaf [2,4,1] [5,6,7,9,10,11,0] 0 1) (.split 4 2 l14 (.split 4 3 (.leaf [2,3,4] [5,6,7,9,10,11,0] 1 1) (.split 4 7 l15 (.split 4 8 (.leaf [2,4,8,16,10,12,1] [5,6,7,9,17,11,0] 0 1) (.split 4 9 l16 (.split 4 10 (.leaf [2,4,10,12,1] [5,6,7,9,17,11,0] 0 1) (.split 4 11 l17 (.split 4 12 (.leaf [2,4,12,1] [5,6,7,9,10,11,0] 0 1) (.split 4 13 (.leaf [2,4,13] [5,6,7,9,10,11,0] 0 1) (.split 4 14 (.leaf [2,4,14] [5,6,7,9,10,11,0] 0 1) (.split 4 15 (.leaf [2,4,15,8,16,10,12,1] [5,6,7,9,17,11,0] 0 1) (.split 4 16 (.leaf [2,4,16,10,12,1] [5,6,7,9,17,11,0] 0 1) (.split 4 17 l18 (.dead 4))))))))))))))))
noncomputable def d1464 : Cert := (.split 6 0 l28 (.split 6 1 (.leaf [2,4,6,1] [5,7,8,9,10,11,0] 0 2) (.split 6 2 l29 (.split 6 3 (.leaf [2,3,4,6] [5,7,8,9,10,11,0] 1 2) (.split 6 4 l30 (.split 6 5 l1041 (.split 6 8 l1042 (.split 6 9 l31 (.split 6 10 (.leaf [2,4,6,10,12,1] [5,7,8,9,17,11,0] 0 2) (.split 6 11 l32 (.split 6 12 (.leaf [2,4,6,12,1] [5,7,8,9,10,11,0] 0 2) (.split 6 13 (.leaf [2,4,6,13] [5,7,8,9,10,11,0] 0 2) (.split 6 14 (.leaf [2,4,6,14] [5,7,8,9,10,11,0] 0 2) (.split 6 16 (.leaf [2,4,6,16,10,12,1] [5,7,8,9,17,11,0] 0 2) (.split 6 17 l33 (.dead 6))))))))))))))))
noncomputable def d1467 : Cert := (.split 4 0 l13 (.split 4 1 (.leaf [2,4,1] [5,7,8,9,10,11,0] 0 2) (.split 4 2 l14 (.split 4 3 (.leaf [2,3,4] [5,7,8,9,10,11,0] 1 2) (.split 4 7 l15 (.split 4 8 l1040 (.split 4 9 l16 (.split 4 10 (.leaf [2,4,10,12,1] [5,7,8,9,17,11,0] 0 2) (.split 4 11 l17 (.split 4 12 (.leaf [2,4,12,1] [5,7,8,9,10,11,0] 0 2) (.split 4 13 (.leaf [2,4,13] [5,7,8,9,10,11,0] 0 2) (.split 4 14 (.leaf [2,4,14] [5,7,8,9,10,11,0] 0 2) (.split 4 15 d1464 (.split 4 16 (.leaf [2,4,16,10,12,1] [5,7,8,9,17,11,0] 0 2) (.split 4 17 l18 (.dead 4))))))))))))))))
noncomputable def d1477 : Cert := (.split 15 0 l78 (.split 15 1 (.leaf [2,4,6,15,1] [5,7,8,9,10,11,0] 0 2) (.split 15 2 l79 (.split 15 3 (.leaf [2,3,4,6,15] [5,7,8,9,10,11,0] 1 2) (.split 15 4 l80 (.split 15 5 d1467 (.split 15 6 l81 (.split 15 9 l82 (.split 15 10 (.leaf [2,4,6,15,10,12,1] [5,7,8,9,17,11,0] 0 2) (.split 15 11 l83 (.split 15 12 (.leaf [2,4,6,15,12,1] [5,7,8,9,10,11,0] 0 2) (.split 15 13 (.leaf [2,4,6,15,13] [5,7,8,9,10,11,0] 0 2) (.split 15 14 (.leaf [2,4,6,15,14] [5,7,8,9,10,11,0] 0 2) (.split 15 16 (.leaf [2,4,6,15,16,10,12,1] [5,7,8,9,17,11,0] 0 2) (.split 15 17 l84 (.dead 15))))))))))))))))
noncomputable def d1516 : Cert := (.split 6 0 l28 (.split 6 1 l1060 (.split 6 2 l29 (.split 6 3 l1061 (.split 6 4 l30 (.split 6 5 l1041 (.split 6 8 l1042 (.split 6 9 l31 (.split 6 10 l1083 (.split 6 11 l32 (.split 6 12 l1062 (.split 6 13 l1063 (.split 6 14 l1064 (.split 6 16 (.leaf [2,4,15,7,9,10,11,0] [5,6,16] 0 0) (.split 6 17 l33 (.dead 6))))))))))))))))
noncomputable def d1519 : Cert := (.split 4 0 l13 (.split 4 1 l1055 (.split 4 2 l14 (.split 4 3 l1056 (.split 4 7 l15 (.split 4 8 l1040 (.split 4 9 l16 (.split 4 10 l1082 (.split 4 11 l17 (.split 4 12 l1057 (.split 4 13 l1058 (.split 4 14 l1059 (.split 4 15 d1516 (.split 4 16 l1087 (.split 4 17 l18 (.dead 4))))))))))))))))
noncomputable def d1542 : Cert := (.split 8 0 l42 (.split 8 1 l1065 (.split 8 2 l43 (.split 8 3 l1066 (.split 8 4 l44 (.split 8 5 l1091 (.split 8 6 l45 (.split 8 7 l1092 (.split 8 10 l1093 (.split 8 11 l46 (.split 8 12 l1067 (.split 8 13 l1068 (.split 8 14 l1069 (.split 8 15 l47 (.split 8 17 l48 (.dead 8))))))))))))))))
noncomputable def d1544 : Cert := (.split 15 0 l78 (.split 15 1 l1070 (.split 15 2 l79 (.split 15 3 l1071 (.split 15 4 l80 (.split 15 5 d1519 (.split 15 6 l81 (.split 15 9 l82 (.split 15 10 l1084 (.split 15 11 l83 (.split 15 12 l1072 (.split 15 13 l1073 (.split 15 14 l1074 (.split 15 16 d1542 (.split 15 17 l84 (.dead 15))))))))))))))))
noncomputable def d1578 : Cert := (.split 6 0 l28 (.split 6 1 l1060 (.split 6 2 l29 (.split 6 3 l1061 (.split 6 4 l30 (.split 6 5 l1041 (.split 6 8 l1042 (.split 6 9 l31 (.split 6 10 l1099 (.split 6 11 l32 (.split 6 12 l1062 (.split 6 13 l1063 (.split 6 14 l1064 (.split 6 16 l1101 (.split 6 17 l33 (.dead 6))))))))))))))))
noncomputable def d1581 : Cert := (.split 4 0 l13 (.split 4 1 l1055 (.split 4 2 l14 (.split 4 3 l1056 (.split 4 7 l15 (.split 4 8 l1040 (.split 4 9 l16 (.split 4 10 l325 (.split 4 11 l17 (.split 4 12 l1057 (.split 4 13 l1058 (.split 4 14 l1059 (.split 4 15 d1578 (.split 4 16 l1087 (.split 4 17 l18 (.dead 4))))))))))))))))
noncomputable def d1604 : Cert := (.split 8 0 l42 (.split 8 1 l1065 (.split 8 2 l43 (.split 8 3 l1066 (.split 8 4 l44 (.split 8 5 l1091 (.split 8 6 l45 (.split 8 7 l1092 (.split 8 10 l1093 (.split 8 11 l46 (.split 8 12 l1067 (.split 8 13 l1068 (.split 8 14 l1069 (.split 8 15 l47 (.split 8 17 l48 (.dead 8))))))))))))))))
noncomputable def d1606 : Cert := (.split 15 0 l78 (.split 15 1 l1070 (.split 15 2 l79 (.split 15 3 l1071 (.split 15 4 l80 (.split 15 5 d1581 (.split 15 6 l81 (.split 15 9 l82 (.split 15 10 l1100 (.split 15 11 l83 (.split 15 12 l1072 (.split 15 13 l1073 (.split 15 14 l1074 (.split 15 16 d1604 (.split 15 17 l84 (.dead 15))))))))))))))))
noncomputable def d1614 : Cert := (.split 16 0 l85 (.split 16 1 (.leaf [2,4,6,15,8,16,1] [5,7,9,10,11,0] 0 3) (.split 16 2 l86 (.split 16 3 (.leaf [2,3,4,6,15,8,16] [5,7,9,10,11,0] 1 3) (.split 16 4 l87 (.split 16 5 d1544 (.split 16 6 l88 (.split 16 7 d1606 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 (.leaf [2,4,6,15,8,16,12,1] [5,7,9,10,11,0] 0 3) (.split 16 13 (.leaf [2,4,6,15,8,16,13] [5,7,9,10,11,0] 0 3) (.split 16 14 (.leaf [2,4,6,15,8,16,14] [5,7,9,10,11,0] 0 3) (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d1653 : Cert := (.split 6 0 l28 (.split 6 1 l1114 (.split 6 2 l29 (.split 6 3 l1115 (.split 6 4 l30 (.split 6 5 l1041 (.split 6 8 l1042 (.split 6 9 l31 (.split 6 10 l1083 (.split 6 11 l32 (.split 6 12 (.leaf [2,4,6,12,0] [5,7,8,16] 0 0) (.split 6 13 l1116 (.split 6 14 l1117 (.split 6 16 l1101 (.split 6 17 l33 (.dead 6))))))))))))))))
noncomputable def d1656 : Cert := (.split 4 0 l13 (.split 4 1 l1110 (.split 4 2 l14 (.split 4 3 l1111 (.split 4 7 l15 (.split 4 8 l1040 (.split 4 9 l16 (.split 4 10 l1082 (.split 4 11 l17 (.split 4 12 (.leaf [2,4,12,0] [5,7,8,16] 0 0) (.split 4 13 l1112 (.split 4 14 l1113 (.split 4 15 d1653 (.split 4 16 l1087 (.split 4 17 l18 (.dead 4))))))))))))))))
noncomputable def d1679 : Cert := (.split 8 0 l42 (.split 8 1 l1118 (.split 8 2 l43 (.split 8 3 l1119 (.split 8 4 l44 (.split 8 5 l1091 (.split 8 6 l45 (.split 8 7 l1092 (.split 8 10 l1093 (.split 8 11 l46 (.split 8 12 l1139 (.split 8 13 l1120 (.split 8 14 l1121 (.split 8 15 l47 (.split 8 17 l48 (.dead 8))))))))))))))))
noncomputable def d1681 : Cert := (.split 15 0 l78 (.split 15 1 l1126 (.split 15 2 l79 (.split 15 3 l1127 (.split 15 4 l80 (.split 15 5 d1656 (.split 15 6 l81 (.split 15 9 l82 (.split 15 10 l1084 (.split 15 11 l83 (.split 15 12 (.leaf [2,4,6,15,12,0] [5,7,8,16] 0 0) (.split 15 13 l1128 (.split 15 14 l1129 (.split 15 16 d1679 (.split 15 17 l84 (.dead 15))))))))))))))))
noncomputable def d1715 : Cert := (.split 6 0 l28 (.split 6 1 l1114 (.split 6 2 l29 (.split 6 3 l1115 (.split 6 4 l30 (.split 6 5 l1041 (.split 6 8 l1042 (.split 6 9 l31 (.split 6 10 l1099 (.split 6 11 l32 (.split 6 12 (.leaf [2,4,6,12,0] [5,7,8,16] 0 1) (.split 6 13 l1116 (.split 6 14 l1117 (.split 6 16 l1101 (.split 6 17 l33 (.dead 6))))))))))))))))
noncomputable def d1718 : Cert := (.split 4 0 l13 (.split 4 1 l1110 (.split 4 2 l14 (.split 4 3 l1111 (.split 4 7 l15 (.split 4 8 l1040 (.split 4 9 l16 (.split 4 10 l325 (.split 4 11 l17 (.split 4 12 (.leaf [2,4,12,0] [5,7,8,16] 0 1) (.split 4 13 l1112 (.split 4 14 l1113 (.split 4 15 d1715 (.split 4 16 l1087 (.split 4 17 l18 (.dead 4))))))))))))))))
noncomputable def d1741 : Cert := (.split 8 0 l42 (.split 8 1 l1118 (.split 8 2 l43 (.split 8 3 l1119 (.split 8 4 l44 (.split 8 5 l1091 (.split 8 6 l45 (.split 8 7 l1092 (.split 8 10 l1093 (.split 8 11 l46 (.split 8 12 l1139 (.split 8 13 l1120 (.split 8 14 l1121 (.split 8 15 l47 (.split 8 17 l48 (.dead 8))))))))))))))))
noncomputable def d1743 : Cert := (.split 15 0 l78 (.split 15 1 l1126 (.split 15 2 l79 (.split 15 3 l1127 (.split 15 4 l80 (.split 15 5 d1718 (.split 15 6 l81 (.split 15 9 l82 (.split 15 10 l1100 (.split 15 11 l83 (.split 15 12 (.leaf [2,4,6,15,12,0] [5,7,8,16] 0 1) (.split 15 13 l1128 (.split 15 14 l1129 (.split 15 16 d1741 (.split 15 17 l84 (.dead 15))))))))))))))))
noncomputable def d1761 : Cert := (.split 10 0 l56 (.split 10 1 (.leaf [2,4,6,15,8,16,10,1] [5,7,9,17,11,0,12] 0 5) (.split 10 2 l57 (.split 10 3 (.leaf [2,3,4,6,15,8,16,10] [5,7,9,17,11,0,12] 1 5) (.split 10 4 l58 (.split 10 5 (.leaf [2,4,6,15,8,16,12,0] [5,7,9,10] 0 0) (.split 10 6 l59 (.split 10 7 (.leaf [2,4,6,15,8,16,12,0] [5,7,9,10] 0 1) (.split 10 8 l60 (.split 10 9 (.leaf [2,4,6,15,8,16,12,0] [5,7,9,10] 0 2) (.split 10 13 (.leaf [2,4,6,15,8,16,10,13] [5,7,9,17,11,0,12] 0 5) (.split 10 14 (.leaf [2,4,6,15,8,16,10,14] [5,7,9,17,11,0,12] 0 5) (.split 10 15 l61 (.split 10 16 l62 (.split 10 17 (.leaf [2,4,6,15,8,16,12,0] [5,7,9,10,17] 0 3) (.dead 10))))))))))))))))
noncomputable def d1766 : Cert := (.split 16 0 l85 (.split 16 1 (.leaf [2,4,6,15,8,16,1] [5,7,9,10,12,0] 0 4) (.split 16 2 l86 (.split 16 3 (.leaf [2,3,4,6,15,8,16] [5,7,9,10,12,0] 1 4) (.split 16 4 l87 (.split 16 5 d1681 (.split 16 6 l88 (.split 16 7 d1743 (.split 16 8 l89 (.split 16 11 l90 (.split 16 12 d1761 (.split 16 13 (.leaf [2,4,6,15,8,16,13] [5,7,9,10,12,0] 0 4) (.split 16 14 (.leaf [2,4,6,15,8,16,14] [5,7,9,10,12,0] 0 4) (.split 16 15 l91 (.split 16 17 l92 (.dead 16))))))))))))))))
noncomputable def d1796 : Cert := (.split 6 0 l28 (.split 6 1 (.leaf [2,4,6,1] [5,7,9,10,11,0,15] 0 1) (.split 6 2 l29 (.split 6 3 (.leaf [2,3,4,6] [5,7,9,10,11,0,15] 1 1) (.split 6 4 l30 (.split 6 5 l1041 (.split 6 8 (.leaf [2,4,6,8,16,10,12,1] [5,7,9,17,11,0,15] 0 1) (.split 6 9 l31 (.split 6 10 (.leaf [2,4,6,10,12,1] [5,7,9,17,11,0,15] 0 1) (.split 6 11 l32 (.split 6 12 (.leaf [2,4,6,12,1] [5,7,9,10,11,0,15] 0 1) (.split 6 13 (.leaf [2,4,6,13] [5,7,9,10,11,0,15] 0 1) (.split 6 14 (.leaf [2,4,6,14] [5,7,9,10,11,0,15] 0 1) (.split 6 16 (.leaf [2,4,6,16,10,12,1] [5,7,9,17,11,0,15] 0 1) (.split 6 17 l33 (.dead 6))))))))))))))))
noncomputable def d1799 : Cert := (.split 4 0 l13 (.split 4 1 (.leaf [2,4,1] [5,7,9,10,11,0,15] 0 1) (.split 4 2 l14 (.split 4 3 (.leaf [2,3,4] [5,7,9,10,11,0,15] 1 1) (.split 4 7 l15 (.split 4 8 (.leaf [2,4,8,16,10,12,1] [5,7,9,17,11,0,15] 0 1) (.split 4 9 l16 (.split 4 10 (.leaf [2,4,10,12,1] [5,7,9,17,11,0,15] 0 1) (.split 4 11 l17 (.split 4 12 (.leaf [2,4,12,1] [5,7,9,10,11,0,15] 0 1) (.split 4 13 (.leaf [2,4,13] [5,7,9,10,11,0,15] 0 1) (.split 4 14 (.leaf [2,4,14] [5,7,9,10,11,0,15] 0 1) (.split 4 15 d1796 (.split 4 16 (.leaf [2,4,16,10,12,1] [5,7,9,17,11,0,15] 0 1) (.split 4 17 l18 (.dead 4))))))))))))))))
noncomputable def d1837 : Cert := (.split 6 0 l28 (.split 6 1 l1198 (.split 6 2 l29 (.split 6 3 l1199 (.split 6 4 l30 (.split 6 5 l1041 (.split 6 8 l1042 (.split 6 9 l31 (.split 6 10 l1200 (.split 6 11 l32 (.split 6 12 l1201 (.split 6 13 l1202 (.split 6 14 l1203 (.split 6 16 (.leaf [2,4,6,16,10,11,0] [5,7,8] 0 0) (.split 6 17 l33 (.dead 6))))))))))))))))
noncomputable def d1840 : Cert := (.split 4 0 l13 (.split 4 1 l1192 (.split 4 2 l14 (.split 4 3 l1193 (.split 4 7 l15 (.split 4 8 l1040 (.split 4 9 l16 (.split 4 10 l1194 (.split 4 11 l17 (.split 4 12 l1195 (.split 4 13 l1196 (.split 4 14 l1197 (.split 4 15 d1837 (.split 4 16 (.leaf [2,4,16,10,11,0] [5,7,8] 0 0) (.split 4 17 l18 (.dead 4))))))))))))))))
noncomputable def d1850 : Cert := (.split 15 0 l78 (.split 15 1 l1210 (.split 15 2 l79 (.split 15 3 l1211 (.split 15 4 l80 (.split 15 5 d1840 (.split 15 6 l81 (.split 15 9 l82 (.split 15 10 l1212 (.split 15 11 l83 (.split 15 12 l1213 (.split 15 13 l1214 (.split 15 14 l1215 (.split 15 16 l1091 (.split 15 17 l84 (.dead 15))))))))))))))))
noncomputable def d1884 : Cert := (.split 6 0 l28 (.split 6 1 l1198 (.split 6 2 l29 (.split 6 3 l1199 (.split 6 4 l30 (.split 6 5 l1041 (.split 6 8 l1042 (.split 6 9 l31 (.split 6 10 l1200 (.split 6 11 l32 (.split 6 12 l1201 (.split 6 13 l1202 (.split 6 14 l1203 (.split 6 16 (.leaf [2,4,6,16,10,11,0] [5,7,8] 0 1) (.split 6 17 l33 (.dead 6))))))))))))))))
noncomputable def d1887 : Cert := (.split 4 0 l13 (.split 4 1 l1192 (.split 4 2 l14 (.split 4 3 l1193 (.split 4 7 l15 (.split 4 8 l1040 (.split 4 9 l16 (.split 4 10 l1194 (.split 4 11 l17 (.split 4 12 l1195 (.split 4 13 l1196 (.split 4 14 l1197 (.split 4 15 d1884 (.split 4 16 (.leaf [2,4,16,10,11,0] [5,7,8] 0 1) (.split 4 17 l18 (.dead 4))))))))))))))))
noncomputable def d1897 : Cert := (.split 15 0 l78 (.split 15 1 l1210 (.split 15 2 l79 (.split 15 3 l1211 (.split 15 4 l80 (.split 15 5 d1887 (.split 15 6 l81 (.split 15 9 l82 (.split 15 10 l1212 (.split 15 11 l83 (.split 15 12 l1213 (.split 15 13 l1214 (.split 15 14 l1215 (.split 15 16 l1092 (.split 15 17 l84 (.dead 15))))))))))))))))
noncomputable def d1905 : Cert := (.split 8 0 l42 (.split 8 1 (.leaf [2,4,6,15,8,1] [5,7,9,10,11,0,16] 0 2) (.split 8 2 l43 (.split 8 3 (.leaf [2,3,4,6,15,8] [5,7,9,10,11,0,16] 1 2) (.split 8 4 l44 (.split 8 5 d1850 (.split 8 6 l45 (.split 8 7 d1897 (.split 8 10 (.leaf [2,4,6,15,8,10,12,1] [5,7,9,17,11,0,16] 0 2) (.split 8 11 l46 (.split 8 12 (.leaf [2,4,6,15,8,12,1] [5,7,9,10,11,0,16] 0 2) (.split 8 13 (.leaf [2,4,6,15,8,13] [5,7,9,10,11,0,16] 0 2) (.split 8 14 (.leaf [2,4,6,15,8,14] [5,7,9,10,11,0,16] 0 2) (.split 8 15 l47 (.split 8 17 l48 (.dead 8))))))))))))))))
noncomputable def d1907 : Cert := (.split 0 3 (.leaf [2,4,6,15,8,16,10,12,1] [5,7,9,17,11,0,3] 0 0) (.split 0 4 d1413 (.split 0 5 (.leaf [2,4,6,15,8,16,10,12,1] [5,7,9,17,11,0] 0 0) (.split 0 6 d1430 (.split 0 7 (.leaf [2,4,6,15,8,16,10,12,1] [5,7,9,17,11,0] 0 1) (.split 0 8 d1477 (.split 0 9 (.leaf [2,4,6,15,8,16,10,12,1] [5,7,9,17,11,0] 0 2) (.split 0 10 d1614 (.split 0 11 (.leaf [2,4,6,15,8,16,10,12,1] [5,7,9,17,11,0] 0 4) (.split 0 12 d1766 (.split 0 13 (.leaf [2,4,6,15,8,16,10,12,1] [5,7,9,17,11,0,13,14,3] 0 0) (.split 0 14 (.leaf [2,4,6,15,8,16,10,12,1] [5,7,9,17,11,0,14,3] 0 0) (.split 0 15 d1799 (.split 0 16 d1905 (.split 0 17 (.leaf [2,4,6,15,8,16,10,12,1] [5,7,9,17,11,0] 0 3) (.dead 0))))))))))))))))
noncomputable def d1924 : Cert := (.split 3 0 (.leaf [2,3,0] [5,4] 0 0) (.split 3 1 (.leaf [2,3,1] [5,4] 0 0) (.split 3 2 (.leaf [2,3] [5,4] 0 0) (.split 3 6 (.leaf [2,3,6,7,9,10,11,0] [5,4] 0 0) (.split 3 7 (.leaf [2,3,7,9,10,11,0] [5,4] 0 0) (.split 3 8 (.leaf [2,3,8,9,10,11,0] [5,4] 0 0) (.split 3 9 (.leaf [2,3,9,10,11,0] [5,4] 0 0) (.split 3 10 (.leaf [2,3,10,11,0] [5,4] 0 0) (.split 3 11 (.leaf [2,3,11,0] [5,4] 0 0) (.split 3 12 (.leaf [2,3,12,0] [5,4] 0 0) (.split 3 13 (.leaf [2,3,13] [5,4] 0 0) (.split 3 14 (.leaf [2,3,14] [5,4] 0 0) (.split 3 15 (.leaf [2,3,15,7,9,10,11,0] [5,4] 0 0) (.split 3 16 (.leaf [2,3,16,10,11,0] [5,4] 0 0) (.split 3 17 (.leaf [2,3,17,11,0] [5,4] 0 0) (.dead 3))))))))))))))))
noncomputable def d1941 : Cert := (.split 7 0 (.leaf [2,4,6,7,0] [5,9,10,12,1,13,14,3] 0 0) (.split 7 1 l34 (.split 7 2 (.leaf [2,4,6,7] [5,9,10,12,1,13,14,3] 0 0) (.split 7 3 l35 (.split 7 4 (.leaf [2,4,6,7] [5,9,10,12,1,13,14,3] 1 0) (.split 7 5 l36 (.split 7 6 (.leaf [2,4,6,7] [5,9,10,12,1,13,14,3] 2 0) (.split 7 10 l37 (.split 7 11 (.leaf [2,4,6,7,11,0] [5,9,10,12,1,13,14,3] 0 0) (.split 7 12 l38 (.split 7 13 l39 (.split 7 14 l40 (.split 7 15 (.leaf [2,4,6,7,15] [5,9,10,12,1,13,14,3] 3 0) (.split 7 16 l41 (.split 7 17 (.leaf [2,4,6,7,17,11,0] [5,9,10,12,1,13,14,3] 0 0) (.dead 7))))))))))))))))
noncomputable def d1958 : Cert := (.split 17 0 (.leaf [2,4,6,7,9,17,0] [5,11,12,1,13,14,3] 0 0) (.split 17 1 l93 (.split 17 2 (.leaf [2,4,6,7,9,17] [5,11,0,1,13,14,3] 0 0) (.split 17 3 l94 (.split 17 4 (.leaf [2,4,6,7,9,17] [5,11,0,1,13,14,3] 1 0) (.split 17 5 l95 (.split 17 6 (.leaf [2,4,6,7,9,17] [5,11,0,1,13,14,3] 2 0) (.split 17 7 l96 (.split 17 8 (.leaf [2,4,6,7,8,9,17] [5,11,0,1,13,14,3] 4 0) (.split 17 9 l97 (.split 17 12 l98 (.split 17 13 l99 (.split 17 14 l100 (.split 17 15 (.leaf [2,4,6,7,9,17,15] [5,11,0,1,13,14,3] 3 0) (.split 17 16 (.leaf [2,4,6,7,9,17,16] [5,11,0,1,13,14,3] 4 0) (.dead 17))))))))))))))))
noncomputable def d1979 : Cert := (.split 9 0 (.leaf [2,4,6,7,9,0] [5,17,10,12,1,13,14,3] 0 0) (.split 9 1 l49 (.split 9 2 (.leaf [2,4,6,7,9] [5,17,10,12,1,13,14,3] 0 0) (.split 9 3 l50 (.split 9 4 (.leaf [2,4,6,7,9] [5,17,10,12,1,13,14,3] 1 0) (.split 9 5 l51 (.split 9 6 (.leaf [2,4,6,7,9] [5,17,10,12,1,13,14,3] 2 0) (.split 9 7 l52 (.split 9 8 (.leaf [2,4,6,7,8,9] [5,17,10,12,1,13,14,3] 4 0) (.split 9 11 (.leaf [2,4,6,7,9,11,0] [5,17,10,12,1,13,14,3] 0 0) (.split 9 12 l53 (.split 9 13 l54 (.split 9 14 l55 (.split 9 15 (.leaf [2,4,6,7,9,15] [5,17,10,12,1,13,14,3] 3 0) (.split 9 16 (.leaf [2,4,6,7,9,16] [5,17,10,12,1,13,14,3] 4 0) (.dead 9))))))))))))))))
noncomputable def d1980 : Cert := (.split 5 0 d15 (.split 5 1 (.leaf [2,4,6,7,9,10,11,0] [5,1,13,14,3] 0 0) (.split 5 2 d1907 (.split 5 3 (.leaf [2,4,6,7,9,10,11,0] [5,3] 0 0) (.split 5 4 d1924 (.split 5 8 (.leaf [2,4,6,7,9,17,11,0] [5,8,16,10,12,1,13,14,3] 0 0) (.split 5 9 d1941 (.split 5 10 (.leaf [2,4,6,7,9,17,11,0] [5,10,12,1,13,14,3] 0 0) (.split 5 11 d1958 (.split 5 12 (.leaf [2,4,6,7,9,10,11,0] [5,12,1,13,14,3] 0 0) (.split 5 13 (.leaf [2,4,6,7,9,10,11,0] [5,13,14,3] 0 0) (.split 5 14 (.leaf [2,4,6,7,9,10,11,0] [5,14,3] 0 0) (.split 5 15 (.leaf [2,4,6,7,9,17,11,0] [5,15,8,16,10,12,1,13,14,3] 0 0) (.split 5 16 (.leaf [2,4,6,7,9,17,11,0] [5,16,10,12,1,13,14,3] 0 0) (.split 5 17 d1979 (.dead 5))))))))))))))))
noncomputable def cert : Cert := d1980

set_option maxRecDepth 100000 in
theorem ok : chkTop 18 NN 2 5 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30796_aux

theorem PEqualNP.Outside.L_lib_30796 : let N : List (List ℕ) := [[1, 2], [2, 13], [3, 4], [4, 5], [5, 6], [6, 7], [7, 15], [8, 9], [9, 16], [10, 17], [11, 12], [0, 12], [0, 1], [2, 14], [2, 3], [7, 8], [9, 10], [10, 11]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30796_aux.sound 18 PEqualNP.Outside.L_lib_30796_aux.NN 2 5 PEqualNP.Outside.L_lib_30796_aux.arcs PEqualNP.Outside.L_lib_30796_aux.cert (by decide) PEqualNP.Outside.L_lib_30796_aux.ok
