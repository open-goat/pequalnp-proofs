import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30827_aux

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
  | x :: y :: r => (32 * x + y) :: chainCodes (y :: r)
  | _ => []

def lastD : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | _ :: y :: r => lastD (y :: r)

def headIs (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: _ => Nat.beq x a

def maskOf (P : List ℕ) : ℕ := P.foldl setBit 0

def lassoCodes (P : List ℕ) (i : ℕ) : List ℕ := (32 * lastD P + P.getD i 0) :: chainCodes P

def lassoOK (n a : ℕ) (P : List ℕ) (i : ℕ) : Bool :=
  headIs a P && Nat.blt i P.length && P.all (fun x => Nat.blt x n)

def deadCodes (n : ℕ) (N : List (List ℕ)) (v : ℕ) : List ℕ :=
  ((List.range n).filter (fun w => !(Nat.beq w v || memNat w (N.getD v [])))).map (fun w => 32 * v + w)

def subB (R G : ℕ) : Bool := Nat.beq (Nat.land R G) R

def chk (n : ℕ) (N : List (List ℕ)) (a b : ℕ) : Cert → ℕ → ℕ → Bool
  | .leaf P Q i j, G, _ =>
      lassoOK n a P i && lassoOK n b Q j && subB (maskOf (lassoCodes P i ++ lassoCodes Q j)) G &&
        Nat.beq (Nat.land (maskOf P) (maskOf Q)) 0
  | .dead v, _, X =>
      Nat.blt v n && Nat.ble (N.getD v []).length 2 && subB (maskOf (deadCodes n N v)) X
  | .split v w y no, G, X =>
      Nat.blt v n && Nat.blt w n &&
        chk n N a b y (setBit G (32 * v + w)) X && chk n N a b no G (setBit X (32 * v + w))

def adjB (n : ℕ) (N : List (List ℕ)) (G : ℕ) : Bool :=
  (List.range n).all (fun u => (List.range n).all (fun w => !(bit G (32 * u + w)) || memNat w (N.getD u [])))

def chkTop (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (L : List ℕ) (c : Cert) : Bool :=
  adjB n N (maskOf L) && chk n N a b c (maskOf L) 0

theorem chain_closed (C : ℕ → Prop) :
    ∀ P : List ℕ, (∀ c ∈ chainCodes P, C c) → ∀ z ∈ P, (∃ y ∈ P, C (32 * z + y)) ∨ lastD P = z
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
    a ∈ P ∧ (∀ z ∈ P, z < n) ∧ ∀ z ∈ P, ∃ y ∈ P, C (32 * z + y) := by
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

theorem sound (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (L : List ℕ) (c : Cert) (hn : n ≤ 32)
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
      (∀ u x, u < n → x < n → G.testBit (32 * u + x) = true → x ∈ M.getD u []) →
      (∀ u x, u < n → x < n → X.testBit (32 * u + x) = true → x ∉ M.getD u []) →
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
      have hin : 32 * v + w ∈ deadCodes n N v := by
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
    · apply iy (setBit G (32 * v + w)) X _ hX hy
      intro u x hu hx hb
      rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact hG u x hu hx hb
      · have h1 : v = u := by omega
        have h2 : w = x := by omega
        subst h1; subst h2; exact hm
    · apply ino G (setBit X (32 * v + w)) hG _ hno
      intro u x hu hx hb
      rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact hX u x hu hx hb
      · have h1 : v = u := by omega
        have h2 : w = x := by omega
        subst h1; subst h2; exact hm

def NN : List (List ℕ) := [[1, 2], [2, 3], [3, 11], [12, 13], [5, 6], [6, 14], [7, 15, 20], [8, 9], [9, 16], [10, 17], [18, 19], [3, 4], [4, 5, 13], [4, 5], [6, 7], [7, 8], [9, 10], [0, 10], [0, 1, 19], [0, 1], [7, 8]]

def arcs : List ℕ := [1,2,34,35,67,75,108,109,133,134,166,174,199,207,212,232,233,265,272,298,305,338,339,355,356,388,389,397,420,421,454,455,487,488,521,522,544,554,576,577,595,608,609,647,648]

noncomputable def l81 : Cert := (.leaf [13,4,6,15,8,0,2,11] [20,7,9,10,18,1,3,12,5,14] 1 1)
noncomputable def l82 : Cert := (.leaf [13,4,6,15,8,2,11] [20,7,9,10,18,1,3,12,5,14] 1 1)
noncomputable def l83 : Cert := (.leaf [13,4,6,15,8] [20,7,9,10,18,1,3,12,5,14] 1 1)
noncomputable def l84 : Cert := (.leaf [13,4,6,15,8] [20,7,9,10,18,1,3,12,5,14] 2 1)
noncomputable def l85 : Cert := (.leaf [13,4,6,15,8,11] [20,7,9,10,18,1,3,12,5,14] 1 1)
noncomputable def l86 : Cert := (.leaf [13,5,14,7,9,10,18,1,3] [20,8,12,4,6] 0 0)
noncomputable def l87 : Cert := (.leaf [13,4,6,15,8] [20,7,9,10,18,1,3,12,5,14] 0 1)
noncomputable def l88 : Cert := (.leaf [13,4,6,15,8] [20,7,9,10,18,1,3,12,5,14] 3 1)
noncomputable def l89 : Cert := (.leaf [13,4,6,15,8,17,0,2,11] [20,7,9,10,18,1,3,12,5,14] 1 1)
noncomputable def l90 : Cert := (.leaf [13,4,6,15,8,18,0,2,11] [20,7,9,10,19,1,3,12,5,14] 1 1)
noncomputable def l91 : Cert := (.leaf [13,4,6,15,8,19,0,2,11] [20,7,9,10,18,1,3,12,5,14] 1 1)
noncomputable def l92 : Cert := (.leaf [13,4,6,7,9,10,18,1,3] [20,8] 0 0)
noncomputable def l137 : Cert := (.leaf [13,5,14,1,3] [20,7,9,17,0,2,11,4,6] 0 1)
noncomputable def l138 : Cert := (.leaf [13,5,14,3] [20,7,9,17,0,2,11,4,6] 0 1)
noncomputable def l139 : Cert := (.leaf [13,5,14] [20,7,9,17,0,2,11,4,6] 1 1)
noncomputable def l140 : Cert := (.leaf [13,4,6,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,5,14] 1 1)
noncomputable def l141 : Cert := (.leaf [13,5,14,10,18,1,3] [20,7,9,17,0,2,11,4,6] 0 1)
noncomputable def l142 : Cert := (.leaf [13,5,14,12] [20,7,9,17,0,2,11,4,6] 1 1)
noncomputable def l143 : Cert := (.leaf [13,5,14] [20,7,9,17,0,2,11,4,6] 0 1)
noncomputable def l144 : Cert := (.leaf [13,4,6,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,5,14,15] 1 1)
noncomputable def l145 : Cert := (.leaf [13,5,14,16,10,18,1,3] [20,7,9,17,0,2,11,4,6] 0 1)
noncomputable def l146 : Cert := (.leaf [13,5,14,18,1,3] [20,7,9,17,0,2,11,4,6] 0 1)
noncomputable def l147 : Cert := (.leaf [13,5,14,19,1,3] [20,7,9,17,0,2,11,4,6] 0 1)
noncomputable def l148 : Cert := (.leaf [13,4,6,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,5,14] 1 0)
noncomputable def l159 : Cert := (.leaf [13,4,6,15,8,16,0,2,11] [20,7,9,10,18,1,3,12,5,14] 1 1)
noncomputable def l160 : Cert := (.leaf [13,4,6,15,8,16,2,11] [20,7,9,10,18,1,3,12,5,14] 1 1)
noncomputable def l161 : Cert := (.leaf [13,4,6,15,8,16] [20,7,9,10,18,1,3,12,5,14] 1 1)
noncomputable def l162 : Cert := (.leaf [13,4,6,15,8,16] [20,7,9,10,18,1,3,12,5,14] 2 1)
noncomputable def l163 : Cert := (.leaf [13,4,6,15,8,16] [20,7,9,10,18,1,3,12,5,14] 4 1)
noncomputable def l164 : Cert := (.leaf [13,4,6,15,8,16,11] [20,7,9,10,18,1,3,12,5,14] 1 1)
noncomputable def l165 : Cert := (.leaf [13,5,14,7,9,10,18,1,3] [20,8,16,12,4,6] 0 0)
noncomputable def l166 : Cert := (.leaf [13,4,6,15,8,16] [20,7,9,10,18,1,3,12,5,14] 0 1)
noncomputable def l167 : Cert := (.leaf [13,4,6,15,8,16] [20,7,9,10,18,1,3,12,5,14] 3 1)
noncomputable def l168 : Cert := (.leaf [13,5,14,7,9,10,18,1,3] [20,8,16,17,0,2,11,4,6] 0 0)
noncomputable def l169 : Cert := (.leaf [13,5,14,7,9,10,19,1,3] [20,8,16,18,0,2,11,4,6] 0 0)
noncomputable def l170 : Cert := (.leaf [13,5,14,7,9,10,18,1,3] [20,8,16,19,0,2,11,4,6] 0 0)
noncomputable def l171 : Cert := (.leaf [13,4,6,7,9,10,18,1,3] [20,8,16] 0 0)
noncomputable def l184 : Cert := (.leaf [13,5,14,7,9,17,0,1,3] [20,8,16,10,19,2,11,4,6] 0 0)
noncomputable def l185 : Cert := (.leaf [13,4,6,15,8,16,10,19] [20,7,9,17,0,1,3,12,5,14] 1 1)
noncomputable def l186 : Cert := (.leaf [13,4,6,15,8,16,10,19] [20,7,9,17,0,1,3,12,5,14] 2 1)
noncomputable def l187 : Cert := (.leaf [13,4,6,15,8,16,10,19] [20,7,9,17,0,1,3,12,5,14] 4 1)
noncomputable def l188 : Cert := (.leaf [13,4,6,15,8,16,10,19] [20,7,9,17,0,1,3,12,5,14] 6 1)
noncomputable def l189 : Cert := (.leaf [13,4,6,15,8,16,10,19,11] [20,7,9,17,0,1,3,12,5,14] 1 1)
noncomputable def l190 : Cert := (.leaf [13,5,14,7,9,17,0,1,3] [20,8,16,10,19,12,4,6] 0 0)
noncomputable def l191 : Cert := (.leaf [13,4,6,15,8,16,10,19] [20,7,9,17,0,1,3,12,5,14] 0 1)
noncomputable def l192 : Cert := (.leaf [13,4,6,15,8,16,10,19] [20,7,9,17,0,1,3,12,5,14] 3 1)
noncomputable def l193 : Cert := (.leaf [13,4,6,15,8,16,10,19] [20,7,9,17,0,1,3,12,5,14] 5 1)
noncomputable def l194 : Cert := (.leaf [13,4,6,7,9,17,0,1,3] [20,8,16,10,18,19] 0 4)
noncomputable def l195 : Cert := (.leaf [13,4,6,7,9,17,0,1,3] [20,8,16,10,19] 0 0)
noncomputable def l355 : Cert := (.leaf [13,5,14,0,1,3] [20,7,8,16] 0 1)
noncomputable def l356 : Cert := (.leaf [13,5,14,2,3] [20,7,8,16] 0 1)
noncomputable def l357 : Cert := (.leaf [13,5,14,9,10,18,1,3] [20,7,8,16] 0 1)
noncomputable def l358 : Cert := (.leaf [13,4,5,14,11] [20,7,8,16] 1 1)
noncomputable def l359 : Cert := (.leaf [13,5,14,17,0,1,3] [20,7,8,16] 0 1)
noncomputable def l364 : Cert := (.leaf [13,4,5,14] [20,8,9,17,0,2,11] 1 1)
noncomputable def l460 : Cert := (.leaf [13,5,14,0,1,3] [20,7,8] 0 1)
noncomputable def l462 : Cert := (.leaf [13,5,14,17,0,1,3] [20,7,8] 0 1)
noncomputable def d19 : Cert := (.split 19 2 l184 (.split 19 3 (.leaf [13,4,1,2,11] [20,7,9,10,19,3,12,5,6] 1 1) (.split 19 4 l185 (.split 19 5 (.leaf [13,4,1,3] [20,7,9,10,19,5,6] 0 1) (.split 19 6 l186 (.split 19 7 (.leaf [13,4,1,3] [20,7,9,10,19] 0 1) (.split 19 8 l187 (.split 19 9 (.leaf [13,4,1,3] [20,7,9,10,19] 0 2) (.split 19 10 l188 (.split 19 11 l189 (.split 19 12 l190 (.split 19 13 l191 (.split 19 14 (.leaf [13,4,1,3] [20,7,9,10,19,14] 0 1) (.split 19 15 l192 (.split 19 16 l193 (.split 19 17 (.leaf [13,4,1,3] [20,7,9,10,19,17] 0 3) (.split 19 18 l194 (.split 19 20 l195 (.dead 19)))))))))))))))))))
noncomputable def d39 : Cert := (.split 1 0 (.leaf [13,4,3] [20,7,9,17,0,1] 0 4) (.split 1 4 (.leaf [13,4,6,15,8,16,10,18,1] [20,7,9,17,0,2,3,12,5,14] 1 1) (.split 1 5 (.leaf [13,4,3] [20,7,9,10,18,1,5,6] 0 1) (.split 1 6 (.leaf [13,4,6,15,8,16,10,18,1] [20,7,9,17,0,2,3,12,5,14] 2 1) (.split 1 7 (.leaf [13,4,3] [20,7,9,10,18,1] 0 1) (.split 1 8 (.leaf [13,4,6,7,9,17,0,2,3] [20,8,16,10,18,1] 0 1) (.split 1 9 (.leaf [13,4,3] [20,7,9,10,18,1] 0 2) (.split 1 10 (.leaf [13,4,6,7,9,17,0,2,3] [20,8,16,10,18,1] 0 3) (.split 1 11 (.leaf [13,5,14,7,9,17,0,2,3] [20,8,16,10,18,1,11,4,6] 0 0) (.split 1 12 (.leaf [13,5,14,7,9,17,0,2,3] [20,8,16,10,18,1,12,4,6] 0 0) (.split 1 13 (.leaf [13,4,6,15,8,16,10,18,1] [20,7,9,17,0,2,3,12,5,14] 0 1) (.split 1 14 (.leaf [13,4,3] [20,7,9,10,18,1,14] 0 1) (.split 1 15 (.leaf [13,4,6,7,9,17,0,2,3] [20,8,16,10,18,1,15] 0 1) (.split 1 16 (.leaf [13,4,6,7,9,17,0,2,3] [20,8,16,10,18,1] 0 2) (.split 1 17 (.leaf [13,4,3] [20,7,9,17,0,1] 0 3) (.split 1 18 (.leaf [13,4,6,7,9,17,0,2,3] [20,8,16,10,18,1] 0 4) (.split 1 19 (.leaf [13,4,6,7,9,17,0,2,3] [20,8,16,10,19,1] 0 4) (.split 1 20 (.leaf [13,4,6,7,9,17,0,2,3] [20,8,16,10,18,1] 0 0) (.dead 1)))))))))))))))))))
noncomputable def d89 : Cert := (.split 19 2 l184 (.split 19 3 (.leaf [13,4,8,16,10,19,3] [20,7,9,17,0,1,2,11] 0 5) (.split 19 4 l185 (.split 19 5 (.leaf [13,5,6,15,8,16,10,19] [20,7,9,17,0,1,2,11] 1 5) (.split 19 6 l186 (.split 19 7 (.leaf [13,4,8,16,1,3] [20,7,9,10,19] 0 1) (.split 19 8 l187 (.split 19 9 (.leaf [13,4,8,16,1,3] [20,7,9,10,19] 0 2) (.split 19 10 l188 (.split 19 11 l189 (.split 19 12 l190 (.split 19 13 l191 (.split 19 14 (.leaf [13,4,6,15,8,16,10,19,14] [20,7,9,17,0,1,2,11] 2 5) (.split 19 15 l192 (.split 19 16 l193 (.split 19 17 (.leaf [13,4,8,16,1,3] [20,7,9,10,19,17] 0 3) (.split 19 18 l194 (.split 19 20 l195 (.dead 19)))))))))))))))))))
noncomputable def d113 : Cert := (.split 14 0 l355 (.split 14 1 l137 (.split 14 2 l356 (.split 14 3 l138 (.split 14 4 (.leaf [13,4,5,14] [20,7,9,10,18,1,2,11] 1 5) (.split 14 5 l139 (.split 14 8 l140 (.split 14 9 l357 (.split 14 10 l141 (.split 14 11 l358 (.split 14 12 l142 (.split 14 13 l143 (.split 14 15 l144 (.split 14 16 l145 (.split 14 17 l359 (.split 14 18 l146 (.split 14 19 l147 (.split 14 20 l148 (.dead 14)))))))))))))))))))
noncomputable def d124 : Cert := (.split 16 0 l159 (.split 16 1 d89 (.split 16 2 l160 (.split 16 3 (.leaf [13,4,8,16,3] [20,7,9,10,18,1,2,11] 0 5) (.split 16 4 l161 (.split 16 5 (.leaf [13,5,6,15,8,16] [20,7,9,10,18,1,2,11] 1 5) (.split 16 6 l162 (.split 16 7 d113 (.split 16 8 l163 (.split 16 11 l164 (.split 16 12 l165 (.split 16 13 l166 (.split 16 14 (.leaf [13,4,6,15,8,16,14] [20,7,9,10,18,1,2,11] 2 5) (.split 16 15 l167 (.split 16 17 l168 (.split 16 18 l169 (.split 16 19 l170 (.split 16 20 l171 (.dead 16)))))))))))))))))))
noncomputable def d152 : Cert := (.split 17 1 (.leaf [13,5,14,7,9,17,1,3] [20,8,16,10,18,0,2,11,4,6] 0 0) (.split 17 2 (.leaf [13,4,8,16,10,18,0] [20,7,9,17,2,3,12,5,6] 2 1) (.split 17 3 (.leaf [13,5,14,7,9,17,3] [20,8,16,10,18,0,2,11,4,6] 0 0) (.split 17 4 (.leaf [13,4,6,7,9,17] [20,8,16,10,18,0,2,11] 1 1) (.split 17 5 (.leaf [13,5,14,7,9,17] [20,8,16,10,18,0,2,11,4,6] 1 0) (.split 17 6 (.leaf [13,5,6,7,9,17] [20,8,16,10,18,0,2,11,4] 2 1) (.split 17 7 (.leaf [13,5,14,7,9,17] [20,8,16,10,18,0,2,11,4,6] 3 0) (.split 17 8 (.leaf [13,4,8,9,17] [20,7,0,1,3,12,5,6] 2 1) (.split 17 9 (.leaf [13,5,14,7,9,17] [20,8,16,10,18,0,2,11,4,6] 4 0) (.split 17 11 (.leaf [13,4,6,7,9,17,11] [20,8,16,10,18,0] 1 1) (.split 17 12 (.leaf [13,5,14,7,9,17,12] [20,8,16,10,18,0,2,11,4,6] 1 0) (.split 17 13 (.leaf [13,5,14,7,9,17] [20,8,16,10,18,0,2,11,4,6] 0 0) (.split 17 14 (.leaf [13,5,14,7,9,17] [20,8,16,10,18,0,2,11,4,6] 2 0) (.split 17 15 (.leaf [13,5,14,7,9,17,15] [20,8,16,10,18,0,2,11,4,6] 3 0) (.split 17 16 (.leaf [13,4,8,9,17,16] [20,7,0,1,3,12,5,6] 3 1) (.split 17 18 (.leaf [13,5,14,7,9,17,18,1,3] [20,8,16,10,19,0,2,11,4,6] 0 0) (.split 17 19 (.leaf [13,5,14,7,9,17,19,1,3] [20,8,16,10,18,0,2,11,4,6] 0 0) (.split 17 20 (.leaf [13,4,6,15,8,16,10,18,1,3] [20,7,9,17] 0 0) (.dead 17)))))))))))))))))))
noncomputable def d184 : Cert := (.split 9 0 (.leaf [13,4,8,9,0] [20,7,17,10,18,1,3,12,5,6] 2 1) (.split 9 1 (.leaf [13,5,14,7,9,1,3] [20,8,16,10,18,0,2,11,4,6] 0 0) (.split 9 2 (.leaf [13,4,6,7,9,2,3] [20,8,16,10,18,0] 0 1) (.split 9 3 (.leaf [13,5,14,7,9,3] [20,8,16,10,18,0,2,11,4,6] 0 0) (.split 9 4 (.leaf [13,4,6,7,9] [20,8,16,10,18,0,2,11] 1 1) (.split 9 5 (.leaf [13,5,14,7,9] [20,8,16,10,18,0,2,11,4,6] 1 0) (.split 9 6 (.leaf [13,5,6,7,9] [20,8,16,10,18,0,2,11,4] 2 1) (.split 9 7 (.leaf [13,5,14,7,9] [20,8,16,10,18,0,2,11,4,6] 3 0) (.split 9 8 (.leaf [13,4,8,9] [20,7,17,0,1,3,12,5,6] 2 1) (.split 9 11 (.leaf [13,4,6,7,9,11] [20,8,16,10,18,0] 1 1) (.split 9 12 (.leaf [13,5,14,7,9,12] [20,8,16,10,18,0,2,11,4,6] 1 0) (.split 9 13 (.leaf [13,5,14,7,9] [20,8,16,10,18,0,2,11,4,6] 0 0) (.split 9 14 (.leaf [13,5,14,7,9] [20,8,16,10,18,0,2,11,4,6] 2 0) (.split 9 15 (.leaf [13,5,14,7,9,15] [20,8,16,10,18,0,2,11,4,6] 3 0) (.split 9 16 (.leaf [13,4,8,9,16] [20,7,17,0,1,3,12,5,6] 3 1) (.split 9 18 (.leaf [13,5,14,7,9,18,1,3] [20,8,16,10,19,0,2,11,4,6] 0 0) (.split 9 19 (.leaf [13,5,14,7,9,19,1,3] [20,8,16,10,18,0,2,11,4,6] 0 0) (.split 9 20 (.leaf [13,4,6,15,8,16,10,18,1,3] [20,7,9] 0 0) (.dead 9)))))))))))))))))))
noncomputable def d188 : Cert := (.split 7 0 d152 (.split 7 1 (.leaf [13,5,14,7,1,3] [20,8,9,17,0,2,11,4,6] 0 0) (.split 7 2 (.leaf [13,4,6,7,2,3] [20,8,9,17,0] 0 1) (.split 7 3 (.leaf [13,5,14,7,3] [20,8,9,17,0,2,11,4,6] 0 0) (.split 7 4 (.leaf [13,4,6,7] [20,8,9,17,0,2,11] 1 1) (.split 7 5 (.leaf [13,5,14,7] [20,8,9,17,0,2,11,4,6] 1 0) (.split 7 6 (.leaf [13,5,6,7] [20,8,9,17,0,2,11,4] 2 1) (.split 7 10 (.leaf [13,5,14,7,10,18,1,3] [20,8,9,17,0,2,11,4,6] 0 0) (.split 7 11 (.leaf [13,4,6,7,11] [20,8,9,17,0] 1 1) (.split 7 12 (.leaf [13,5,14,7,12] [20,8,9,17,0,2,11,4,6] 1 0) (.split 7 13 (.leaf [13,5,14,7] [20,8,9,17,0,2,11,4,6] 0 0) (.split 7 14 (.leaf [13,5,14,7] [20,8,9,17,0,2,11,4,6] 2 0) (.split 7 15 (.leaf [13,5,14,7,15] [20,8,9,17,0,2,11,4,6] 3 0) (.split 7 16 (.leaf [13,5,14,7,16,10,18,1,3] [20,8,9,17,0,2,11,4,6] 0 0) (.split 7 17 d184 (.split 7 18 (.leaf [13,5,14,7,18,1,3] [20,8,9,17,0,2,11,4,6] 0 0) (.split 7 19 (.leaf [13,5,14,7,19,1,3] [20,8,9,17,0,2,11,4,6] 0 0) (.split 7 20 (.leaf [13,4,6,15,8,9,10,18,1,3] [20,7] 0 0) (.dead 7)))))))))))))))))))
noncomputable def d215 : Cert := (.split 14 0 l355 (.split 14 1 l137 (.split 14 2 (.leaf [13,5,14,2,3] [20,7,9,10,18,0] 0 3) (.split 14 3 l138 (.split 14 4 l364 (.split 14 5 l139 (.split 14 8 l140 (.split 14 9 l357 (.split 14 10 l141 (.split 14 11 (.leaf [13,4,5,14,11] [20,7,9,10,18,0] 1 3) (.split 14 12 l142 (.split 14 13 l143 (.split 14 15 l144 (.split 14 16 l145 (.split 14 17 l359 (.split 14 18 l146 (.split 14 19 l147 (.split 14 20 l148 (.dead 14)))))))))))))))))))
noncomputable def d226 : Cert := (.split 16 0 l159 (.split 16 1 (.leaf [13,4,8,16,1,3] [20,7,9,10,18,0] 0 3) (.split 16 2 l160 (.split 16 3 (.leaf [13,4,8,16,3] [20,7,9,10,18,0] 0 3) (.split 16 4 l161 (.split 16 5 (.leaf [13,5,6,15,8,16] [20,7,9,10,18,0] 1 3) (.split 16 6 l162 (.split 16 7 d215 (.split 16 8 l163 (.split 16 11 l164 (.split 16 12 l165 (.split 16 13 l166 (.split 16 14 (.leaf [13,4,6,15,8,16,14] [20,7,9,10,18,0] 2 3) (.split 16 15 l167 (.split 16 17 l168 (.split 16 18 l169 (.split 16 19 l170 (.split 16 20 l171 (.dead 16)))))))))))))))))))
noncomputable def d245 : Cert := (.split 2 0 (.leaf [13,5,14,7,9,17,0,2] [20,8,16,10,18,1,3,12,4,6] 6 0) (.split 2 1 (.leaf [13,4,6,7,9,17,0,11] [20,8,16,10,18,1,2] 1 5) (.split 2 4 (.leaf [13,4,8,16,10,18,1,2] [20,7,9,17,0,11,3,12,5,6] 1 1) (.split 2 5 (.leaf [13,5,14,7,9,17,0,2] [20,8,16,10,18,1,3,12,4,6] 1 0) (.split 2 6 (.leaf [13,4,8,16,10,18,1,3] [20,7,9,17,0,2,6] 0 1) (.split 2 7 (.leaf [13,5,14,7,9,17,0,2] [20,8,16,10,18,1,3,12,4,6] 3 0) (.split 2 8 (.leaf [13,4,6,7,9,17,0,11] [20,8,16,10,18,1,2] 1 1) (.split 2 9 (.leaf [13,5,14,7,9,17,0,2] [20,8,16,10,18,1,3,12,4,6] 4 0) (.split 2 10 (.leaf [13,4,6,7,9,17,0,11] [20,8,16,10,18,1,2] 1 3) (.split 2 12 (.leaf [13,4,6,15,8,16,10,18,1,3] [20,7,9,17,0,2,12,5,14] 0 1) (.split 2 13 (.leaf [13,5,14,7,9,17,0,2] [20,8,16,10,18,1,3,12,4,6] 0 0) (.split 2 14 (.leaf [13,5,14,7,9,17,0,2] [20,8,16,10,18,1,3,12,4,6] 2 0) (.split 2 15 (.leaf [13,5,14,7,9,17,0,2,15] [20,8,16,10,18,1,3,12,4,6] 3 0) (.split 2 16 (.leaf [13,4,6,7,9,17,0,11] [20,8,16,10,18,1,2] 1 2) (.split 2 17 (.leaf [13,5,14,7,9,17,0,2] [20,8,16,10,18,1,3,12,4,6] 5 0) (.split 2 18 (.leaf [13,5,14,7,9,17,0,2,18] [20,8,16,10,19,1,3,12,4,6] 6 0) (.split 2 19 (.leaf [13,5,14,7,9,17,0,2,19] [20,8,16,10,18,1,3,12,4,6] 6 0) (.split 2 20 (.leaf [13,4,6,15,8,16,10,18,1,3] [20,7,9,17,0,2] 0 0) (.dead 2)))))))))))))))))))
noncomputable def d275 : Cert := (.split 14 0 l460 (.split 14 1 l137 (.split 14 2 (.leaf [13,5,14,2,3] [20,7,9,17,0,16] 0 2) (.split 14 3 l138 (.split 14 4 l364 (.split 14 5 l139 (.split 14 8 l140 (.split 14 9 (.leaf [13,5,14,9,17,0,16] [20,7,8] 3 1) (.split 14 10 l141 (.split 14 11 (.leaf [13,4,5,14,11] [20,7,9,17,0,16] 1 2) (.split 14 12 l142 (.split 14 13 l143 (.split 14 15 l144 (.split 14 16 l145 (.split 14 17 l462 (.split 14 18 l146 (.split 14 19 l147 (.split 14 20 l148 (.dead 14)))))))))))))))))))
noncomputable def d286 : Cert := (.split 8 0 l81 (.split 8 1 (.leaf [13,4,8,1,3] [20,7,9,17,0,16] 0 2) (.split 8 2 l82 (.split 8 3 (.leaf [13,4,8,3] [20,7,9,17,0,16] 0 2) (.split 8 4 l83 (.split 8 5 (.leaf [13,5,6,15,8] [20,7,9,17,0,16] 1 2) (.split 8 6 l84 (.split 8 7 d275 (.split 8 10 (.leaf [13,4,8,10,18,1,3] [20,7,9,17,0,16] 0 2) (.split 8 11 l85 (.split 8 12 l86 (.split 8 13 l87 (.split 8 14 (.leaf [13,4,6,15,8,14] [20,7,9,17,0,16] 2 2) (.split 8 15 l88 (.split 8 17 l89 (.split 8 18 l90 (.split 8 19 l91 (.split 8 20 l92 (.dead 8)))))))))))))))))))
noncomputable def d291 : Cert := (.split 0 3 (.leaf [13,5,14,7,9,17,0,3] [20,8,16,10,18,1,2,11,4,6] 0 0) (.split 0 4 (.leaf [13,4,6,7,9,17,0] [20,8,16,10,18,1,2,11] 1 1) (.split 0 5 (.leaf [13,5,14,7,9,17,0] [20,8,16,10,18,1,2,11,4,6] 1 0) (.split 0 6 (.leaf [13,5,6,7,9,17,0] [20,8,16,10,18,1,2,11,4] 2 1) (.split 0 7 (.leaf [13,5,14,7,9,17,0] [20,8,16,10,18,1,2,11,4,6] 3 0) (.split 0 8 d188 (.split 0 9 (.leaf [13,5,14,7,9,17,0] [20,8,16,10,18,1,2,11,4,6] 4 0) (.split 0 10 d226 (.split 0 11 d245 (.split 0 12 (.leaf [13,5,14,7,9,17,0,12] [20,8,16,10,18,1,2,11,4,6] 1 0) (.split 0 13 (.leaf [13,5,14,7,9,17,0] [20,8,16,10,18,1,2,11,4,6] 0 0) (.split 0 14 (.leaf [13,5,14,7,9,17,0] [20,8,16,10,18,1,2,11,4,6] 2 0) (.split 0 15 (.leaf [13,5,14,7,9,17,0,15] [20,8,16,10,18,1,2,11,4,6] 3 0) (.split 0 16 d286 (.split 0 17 (.leaf [13,5,14,7,9,17,0] [20,8,16,10,18,1,2,11,4,6] 5 0) (.split 0 18 (.leaf [13,5,14,7,9,17,0,18] [20,8,16,10,19,1,2,11,4,6] 6 0) (.split 0 19 (.leaf [13,5,14,7,9,17,0,19] [20,8,16,10,18,1,2,11,4,6] 6 0) (.split 0 20 (.leaf [13,4,6,15,8,16,10,18,1,3] [20,7,9,17,0] 0 0) (.dead 0)))))))))))))))))))
noncomputable def d318 : Cert := (.split 14 0 l355 (.split 14 1 l137 (.split 14 2 l356 (.split 14 3 l138 (.split 14 4 (.leaf [13,4,5,14] [20,7,9,10,18,0,2,11] 1 3) (.split 14 5 l139 (.split 14 8 l140 (.split 14 9 l357 (.split 14 10 l141 (.split 14 11 l358 (.split 14 12 l142 (.split 14 13 l143 (.split 14 15 l144 (.split 14 16 l145 (.split 14 17 l359 (.split 14 18 l146 (.split 14 19 l147 (.split 14 20 l148 (.dead 14)))))))))))))))))))
noncomputable def d329 : Cert := (.split 16 0 l159 (.split 16 1 (.leaf [13,4,8,16,1,3] [20,7,9,10,18,0,2,11] 0 3) (.split 16 2 l160 (.split 16 3 (.leaf [13,4,8,16,3] [20,7,9,10,18,0,2,11] 0 3) (.split 16 4 l161 (.split 16 5 (.leaf [13,5,6,15,8,16] [20,7,9,10,18,0,2,11] 1 3) (.split 16 6 l162 (.split 16 7 d318 (.split 16 8 l163 (.split 16 11 l164 (.split 16 12 l165 (.split 16 13 l166 (.split 16 14 (.leaf [13,4,6,15,8,16,14] [20,7,9,10,18,0,2,11] 2 3) (.split 16 15 l167 (.split 16 17 l168 (.split 16 18 l169 (.split 16 19 l170 (.split 16 20 l171 (.dead 16)))))))))))))))))))
noncomputable def d359 : Cert := (.split 14 0 l460 (.split 14 1 l137 (.split 14 2 (.leaf [13,5,14,2,3] [20,7,8] 0 1) (.split 14 3 l138 (.split 14 4 (.leaf [13,4,5,14] [20,7,9,17,0,2,11,16] 1 2) (.split 14 5 l139 (.split 14 8 l140 (.split 14 9 (.leaf [13,5,14,9,10,18,1,3] [20,7,8] 0 1) (.split 14 10 l141 (.split 14 11 (.leaf [13,4,5,14,11] [20,7,8] 1 1) (.split 14 12 l142 (.split 14 13 l143 (.split 14 15 l144 (.split 14 16 l145 (.split 14 17 l462 (.split 14 18 l146 (.split 14 19 l147 (.split 14 20 l148 (.dead 14)))))))))))))))))))
noncomputable def d370 : Cert := (.split 8 0 l81 (.split 8 1 (.leaf [13,4,8,1,3] [20,7,9,17,0,2,11,16] 0 2) (.split 8 2 l82 (.split 8 3 (.leaf [13,4,8,3] [20,7,9,17,0,2,11,16] 0 2) (.split 8 4 l83 (.split 8 5 (.leaf [13,5,6,15,8] [20,7,9,17,0,2,11,16] 1 2) (.split 8 6 l84 (.split 8 7 d359 (.split 8 10 (.leaf [13,4,8,10,18,1,3] [20,7,9,17,0,2,11,16] 0 2) (.split 8 11 l85 (.split 8 12 l86 (.split 8 13 l87 (.split 8 14 (.leaf [13,4,6,15,8,14] [20,7,9,17,0,2,11,16] 2 2) (.split 8 15 l88 (.split 8 17 l89 (.split 8 18 l90 (.split 8 19 l91 (.split 8 20 l92 (.dead 8)))))))))))))))))))
noncomputable def d375 : Cert := (.split 11 0 (.leaf [13,5,14,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,4,6] 6 0) (.split 11 1 d124 (.split 11 2 (.leaf [13,5,14,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,4,6] 7 0) (.split 11 5 (.leaf [13,5,14,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,4,6] 1 0) (.split 11 6 (.leaf [13,4,8,16,10,18,1,3] [20,7,9,17,0,2,11,6] 0 1) (.split 11 7 (.leaf [13,5,14,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,4,6] 3 0) (.split 11 8 d291 (.split 11 9 (.leaf [13,5,14,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,4,6] 4 0) (.split 11 10 d329 (.split 11 12 (.leaf [13,4,6,15,8,16,10,18,1,3] [20,7,9,17,0,2,11,12,5,14] 0 1) (.split 11 13 (.leaf [13,5,14,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,4,6] 0 0) (.split 11 14 (.leaf [13,5,14,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,4,6] 2 0) (.split 11 15 (.leaf [13,5,14,7,9,17,0,2,11,15] [20,8,16,10,18,1,3,12,4,6] 3 0) (.split 11 16 d370 (.split 11 17 (.leaf [13,5,14,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,4,6] 5 0) (.split 11 18 (.leaf [13,4,6,15,8,16,10,19,1,3] [20,7,9,17,0,2,11,18] 0 4) (.split 11 19 (.leaf [13,4,6,15,8,16,10,18,1,3] [20,7,9,17,0,2,11,19] 0 4) (.split 11 20 (.leaf [13,4,6,15,8,16,10,18,1,3] [20,7,9,17,0,2,11] 0 0) (.dead 11)))))))))))))))))))
noncomputable def d382 : Cert := (.split 20 0 (.leaf [13,5,14,7,9,10,18,1,3] [20,0,2,11,4,6] 0 0) (.split 20 1 (.leaf [13,4,8,9,17,0,2,11] [20,1,3,12,5,6] 1 0) (.split 20 2 (.leaf [13,5,14,7,9,10,18,1,3] [20,2,11,4,6] 0 0) (.split 20 3 (.leaf [13,4,8,9,17,0,2,11] [20,3,12,5,6] 1 0) (.split 20 4 (.leaf [13,5,14,7,9,10,18,1,3] [20,4,6] 0 0) (.split 20 5 (.leaf [13,4,8,9,10,18,1,3] [20,5,6] 0 0) (.split 20 6 (.leaf [13,5,14,7,9,10,18,1,3] [20,6] 0 0) (.split 20 9 (.leaf [13,5,14,7,8,16,10,18,1,3] [20,9,17,0,2,11,4,6] 0 0) (.split 20 10 (.leaf [13,4,8,9,17,0,2,11] [20,10,18,1,3,12,5,6] 1 0) (.split 20 11 (.leaf [13,5,14,7,9,10,18,1,3] [20,11,4,6] 0 0) (.split 20 12 (.leaf [13,5,14,7,9,10,18,1,3] [20,12,4,6] 0 0) (.split 20 13 d375 (.split 20 14 (.leaf [13,4,8,9,10,18,1,3] [20,14,6] 0 0) (.split 20 15 (.leaf [13,4,8,9,10,18,1,3] [20,15] 0 0) (.split 20 16 (.leaf [13,4,8,9,17,0,2,11] [20,16,10,18,1,3,12,5,6] 1 0) (.split 20 17 (.leaf [13,5,14,7,9,10,18,1,3] [20,17,0,2,11,4,6] 0 0) (.split 20 18 (.leaf [13,5,14,7,9,10,19,1,3] [20,18,0,2,11,4,6] 0 0) (.split 20 19 (.leaf [13,5,14,7,9,10,18,1,3] [20,19,0,2,11,4,6] 0 0) (.dead 20)))))))))))))))))))
noncomputable def d383 : Cert := (.split 15 0 (.leaf [13,4,6,15,0,2,11] [20,7,9,10,18,1,3,12,5,14] 1 1) (.split 15 1 (.leaf [13,5,6,15,1,3] [20,8,9,17,0,2,11,4] 0 1) (.split 15 2 (.leaf [13,4,6,15,2,11] [20,7,9,10,18,1,3,12,5,14] 1 1) (.split 15 3 (.leaf [13,5,6,15,3] [20,8,9,17,0,2,11,4] 0 1) (.split 15 4 (.leaf [13,4,6,15] [20,7,9,10,18,1,3,12,5,14] 1 1) (.split 15 5 (.leaf [13,5,6,15] [20,8,9,17,0,2,11,4] 1 1) (.split 15 6 (.leaf [13,4,6,15] [20,7,9,10,18,1,3,12,5,14] 2 1) (.split 15 9 (.leaf [13,4,6,15,9,17,0,2,11] [20,7,8,16,10,18,1,3,12,5,14] 1 1) (.split 15 10 (.leaf [13,5,6,15,10,18,1,3] [20,8,9,17,0,2,11,4] 0 1) (.split 15 11 (.leaf [13,4,6,15,11] [20,7,9,10,18,1,3,12,5,14] 1 1) (.split 15 12 (.leaf [13,5,6,15,12] [20,8,9,17,0,2,11,4] 1 1) (.split 15 13 (.leaf [13,4,6,15] [20,7,9,10,18,1,3,12,5,14] 0 1) (.split 15 14 (.leaf [13,5,6,15,14] [20,8,9,17,0,2,11,4] 2 1) (.split 15 16 (.leaf [13,5,6,15,16,10,18,1,3] [20,8,9,17,0,2,11,4] 0 1) (.split 15 17 (.leaf [13,4,6,15,17,0,2,11] [20,7,9,10,18,1,3,12,5,14] 1 1) (.split 15 18 (.leaf [13,4,6,15,18,0,2,11] [20,7,9,10,19,1,3,12,5,14] 1 1) (.split 15 19 (.leaf [13,4,6,15,19,0,2,11] [20,7,9,10,18,1,3,12,5,14] 1 1) (.split 15 20 d382 (.dead 15)))))))))))))))))))
noncomputable def d403 : Cert := (.split 16 0 l159 (.split 16 1 (.leaf [13,4,10,18,0,2,11] [20,8,16,1,3,12,5,6] 1 0) (.split 16 2 l160 (.split 16 3 (.leaf [13,4,10,18,0,2,11] [20,8,16,3,12,5,6] 1 0) (.split 16 4 l161 (.split 16 5 (.leaf [13,4,10,18,1,3] [20,8,16,5,6] 0 0) (.split 16 6 l162 (.split 16 7 (.leaf [13,4,10,18,1,3] [20,7,8,16] 0 1) (.split 16 8 l163 (.split 16 11 l164 (.split 16 12 l165 (.split 16 13 l166 (.split 16 14 (.leaf [13,4,10,18,1,3] [20,7,8,16,14] 0 1) (.split 16 15 l167 (.split 16 17 l168 (.split 16 18 l169 (.split 16 19 l170 (.split 16 20 l171 (.dead 16)))))))))))))))))))
noncomputable def d427 : Cert := (.split 8 0 l81 (.split 8 1 (.leaf [13,5,6,15,8,1,3] [20,7,9,17,0,2,11,4,16] 0 2) (.split 8 2 l82 (.split 8 3 (.leaf [13,5,6,15,8,3] [20,7,9,17,0,2,11,4,16] 0 2) (.split 8 4 l83 (.split 8 5 (.leaf [13,5,6,15,8] [20,7,9,17,0,2,11,4,16] 1 2) (.split 8 6 l84 (.split 8 7 (.leaf [13,4,16,10,18,1,3] [20,7,8] 0 1) (.split 8 10 (.leaf [13,4,16,9,17,0,2,11] [20,8,10,18,1,3,12,5,6] 1 0) (.split 8 11 l85 (.split 8 12 l86 (.split 8 13 l87 (.split 8 14 (.leaf [13,5,6,15,8,14] [20,7,9,17,0,2,11,4,16] 2 2) (.split 8 15 l88 (.split 8 17 l89 (.split 8 18 l90 (.split 8 19 l91 (.split 8 20 l92 (.dead 8)))))))))))))))))))
noncomputable def d432 : Cert := (.split 4 0 (.leaf [13,4,0,2,11] [20,7,9,10,18,1,3,12,5,6] 1 1) (.split 4 1 d19 (.split 4 2 (.leaf [13,4,2,11] [20,7,9,10,18,1,3,12,5,6] 1 1) (.split 4 3 d39 (.split 4 7 (.leaf [13,4,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,5,6] 1 0) (.split 4 8 d383 (.split 4 9 (.leaf [13,4,9,17,0,2,11] [20,8,16,10,18,1,3,12,5,6] 1 0) (.split 4 10 d403 (.split 4 11 (.leaf [13,4,11] [20,7,9,10,18,1,3,12,5,6] 1 1) (.split 4 12 (.leaf [13,5,6,15,8,16,10,18,1,3] [20,7,9,17,0,2,11,4,12] 0 7) (.split 4 13 (.leaf [13,4] [20,7,9,10,18,1,3,12,5,6] 0 1) (.split 4 14 (.leaf [13,4,14,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,5,6] 1 0) (.split 4 15 (.leaf [13,4,15,7,9,17,0,2,11] [20,8,16,10,18,1,3,12,5,6] 1 0) (.split 4 16 d427 (.split 4 17 (.leaf [13,4,17,0,2,11] [20,7,9,10,18,1,3,12,5,6] 1 1) (.split 4 18 (.leaf [13,4,18,0,2,11] [20,7,9,10,19,1,3,12,5,6] 1 1) (.split 4 19 (.leaf [13,4,19,0,2,11] [20,7,9,10,18,1,3,12,5,6] 1 1) (.split 4 20 (.leaf [13,5,6,15,8,16,10,18,1,3] [20,7,9,17,0,2,11,4] 0 0) (.dead 4)))))))))))))))))))
noncomputable def cert : Cert := d432

set_option maxRecDepth 100000 in
theorem ok : chkTop 21 NN 13 20 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30827_aux

theorem PEqualNP.Outside.L_lib_30827 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 11], [12, 13], [5, 6], [6, 14], [7, 15, 20], [8, 9], [9, 16], [10, 17], [18, 19], [3, 4], [4, 5, 13], [4, 5], [6, 7], [7, 8], [9, 10], [0, 10], [0, 1, 19], [0, 1], [7, 8]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30827_aux.sound 21 PEqualNP.Outside.L_lib_30827_aux.NN 13 20 PEqualNP.Outside.L_lib_30827_aux.arcs PEqualNP.Outside.L_lib_30827_aux.cert (by decide) PEqualNP.Outside.L_lib_30827_aux.ok
