import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29978

inductive Tree where
  | L (a b : ℕ)
  | B (v : ℕ) (cs : List (ℕ × Tree))

def ok (n : ℕ) (Ms : List ℕ) (E : List (ℕ × ℕ)) (A : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || (Ms.getD u 0 &&& A) != 0 ||
    E.any (fun p => p.1 == u && p.2 < n && A.testBit p.2))

def maskOK (n : ℕ) (N : List (List ℕ)) (Ms : List ℕ) : Bool :=
  (List.range n).all (fun u => decide (Ms.getD u 0 < 2 ^ n) &&
    (List.range n).all (fun w => !(Ms.getD u 0).testBit w || decide (w ∈ N.getD u [])))

def lookup (w : ℕ) : List (ℕ × Tree) → Option Tree
  | [] => none
  | (k, t) :: rest => if k == w then some t else lookup w rest

def checkTree : ℕ → ℕ → List (List ℕ) → List ℕ → ℕ → ℕ → List (ℕ × ℕ) → Tree → Bool
  | 0, _, _, _, _, _, _, _ => false
  | _ + 1, n, _, Ms, s0, t0, E, .L a b =>
    (a &&& b) == 0 && a.testBit s0 && b.testBit t0 &&
      decide (s0 < n) && decide (t0 < n) && ok n Ms E a && ok n Ms E b
  | fuel + 1, n, N, Ms, s0, t0, E, .B v cs =>
    decide (v < n) && decide ((N.getD v []).toFinset.card < 3) &&
      (List.range n).all (fun w =>
        decide (w = v) || decide (w ∈ N.getD v []) ||
          match lookup w cs with
          | none => false
          | some sub => checkTree fuel n N Ms s0 t0 ((v, w) :: E) sub)

theorem ex (K L : List ℕ) (hc : K.toFinset.card < L.toFinset.card) : ∃ w ∈ L, w ∉ K := by
  by_contra h
  have h1 : ∀ w ∈ L, w ∈ K := fun w hw => by
    by_contra hwk
    exact h ⟨w, hw, hwk⟩
  have hs : L.toFinset ⊆ K.toFinset := fun x hx => List.mem_toFinset.mpr (h1 x (List.mem_toFinset.mp hx))
  exact absurd (Finset.card_le_card hs) (by omega)

theorem exists_bit_and {n m A : ℕ} (hm : m < 2 ^ n) (hne : (m &&& A) != 0) :
    ∃ w < n, m.testBit w = true ∧ A.testBit w = true := by
  have h0 : m &&& A ≠ 0 := by simpa using hne
  by_contra hall
  apply h0
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hw : w < n
  · cases hmw : m.testBit w with
    | false => rfl
    | true =>
      cases hAw : A.testBit w with
      | false => rfl
      | true => exact absurd ⟨w, hw, hmw, hAw⟩ hall
  · have : m.testBit w = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hw)))
    rw [this]; rfl

theorem walk (M N : List (List ℕ)) (Ms : List ℕ) (n : ℕ) (E : List (ℕ × ℕ)) (A s0 : ℕ)
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hMs : maskOK n N Ms = true)
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a [])
    (hok : ok n Ms E A = true) (hs : A.testBit s0 = true) (hs0 : s0 < n) :
    ∃ p : ℕ → ℕ, p 0 = s0 ∧ (∀ i, p i < n ∧ A.testBit (p i) = true) ∧
      ∀ i, p (i + 1) ∈ M.getD (p i) [] := by
  have step : ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [] := by
    intro u hu hA
    have h1 := hok
    simp only [ok, List.all_eq_true, List.mem_range] at h1
    have h2 := h1 u hu
    simp only [hA, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h2
    rcases h2 with hbit | hany
    · have hm1 := hMs
      simp only [maskOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hm1
      obtain ⟨hlt, hmem⟩ := hm1 u hu
      obtain ⟨w, hw, hmw, hAw⟩ := exists_bit_and hlt hbit
      have h3 := hmem w hw
      simp only [hmw, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h3
      exact ⟨w, hw, hAw, hN u hu w h3⟩
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hany
      obtain ⟨⟨a, b⟩, hab, ⟨ha, hb⟩, hAb⟩ := hany
      subst ha
      exact ⟨b, hb, hAb, hE a b hab⟩
  classical
  let f : ℕ → ℕ := fun u => if h : u < n ∧ A.testBit u = true then Classical.choose (step u h.1 h.2) else 0
  have hf' : ∀ u, u < n → A.testBit u = true → f u < n ∧ A.testBit (f u) = true ∧ f u ∈ M.getD u [] := by
    intro u hu hA
    have h3 := Classical.choose_spec (step u hu hA)
    have h4 : f u = Classical.choose (step u hu hA) := by simp only [f, hu, hA, and_self, ↓reduceDIte]
    rw [h4]
    exact h3
  have inv : ∀ i, f^[i] s0 < n ∧ A.testBit (f^[i] s0) = true := by
    intro i
    induction i with
    | zero => exact ⟨hs0, hs⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hf' _ ih.1 ih.2).1, (hf' _ ih.1 ih.2).2.1⟩
  refine ⟨fun i => f^[i] s0, rfl, inv, fun i => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact (hf' _ (inv i).1 (inv i).2).2.2

theorem fin {M N : List (List ℕ)} {Ms : List ℕ} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hMs : maskOK n N Ms = true)
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (A B : ℕ)
    (hall : ((A &&& B) == 0 && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n) && ok n Ms E A && ok n Ms E B) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  obtain ⟨⟨⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, h4⟩, hA⟩, hB⟩ := hall
  obtain ⟨p, hp0, hpA, hpM⟩ := walk M N Ms n E A s0 hN hMs hE hA h1 h3
  obtain ⟨q, hq0, hqB, hqM⟩ := walk M N Ms n E B t0 hN hMs hE hB h2 h4
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpM i, hqM i⟩, fun i j hij => ?_⟩
  have hbit := congrArg (fun x => x.testBit (p i)) hd
  rw [Nat.testBit_and, Nat.zero_testBit, (hpA i).2, hij, (hqB j).2] at hbit
  exact Bool.noConfusion hbit

theorem tree_sound {M N : List (List ℕ)} {Ms : List ℕ} {n s0 t0 : ℕ}
    (hM : ∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hMs : maskOK n N Ms = true)
    (fuel : ℕ) (T : Tree) (E : List (ℕ × ℕ))
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a [])
    (hchk : checkTree fuel n N Ms s0 t0 E T = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel generalizing T E with
  | zero => simp [checkTree] at hchk
  | succ fuel ih =>
    cases T with
    | L a b =>
      exact fin (fun v hv => (hM v hv).1) hMs hE a b hchk
    | B v cs =>
      simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
      obtain ⟨⟨hv, hdeg⟩, hall⟩ := hchk
      obtain ⟨w, hwM, hwK⟩ := ex (N.getD v []) (M.getD v []) (lt_of_lt_of_le hdeg (hM v hv).2.2)
      obtain ⟨hwlt, hwne⟩ := (hM v hv).2.1 w hwM
      have h1 := hall w hwlt
      simp only [Bool.or_eq_true, decide_eq_true_eq, hwne, hwK, false_or] at h1
      cases hlu : lookup w cs with
      | none => simp [hlu] at h1
      | some sub =>
        simp only [hlu] at h1
        have hE' : ∀ a b, (a, b) ∈ (v, w) :: E → b ∈ M.getD a [] := by
          intro a b hm
          rcases List.mem_cons.mp hm with hEq | hm
          · cases hEq; exact hwM
          · exact hE a b hm
        exact ih sub ((v, w) :: E) hE' h1

def N0 : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 5], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [2, 3], [5, 6], [0, 6], [0, 1]]
def Ms0 : List ℕ := [384, 516, 24, 48, 1056, 2112, 4097, 262, 6, 12, 96, 65, 3]

def cert : Tree := (.B 1 [(0,(.B 6 [(1,(.B 10 [(0,(.L 618 5269)),(1,(.B 11 [(1,(.L 2602 5333)),(2,(.L 2620 4291)),(3,(.L 2620 4291)),(4,(.L 2620 4291)),(5,(.L 2620 4291)),(7,(.L 2748 4419)),(8,(.L 2876 4291)),(9,(.L 2620 4291)),(10,(.L 3644 4291)),(12,(.B 12 [(2,(.L 2731 5204)),(3,(.L 1558 4200)),(4,(.L 2733 5200)),(5,(.L 1566 4192)),(6,(.L 2749 4160)),(7,(.L 2859 5332)),(8,(.L 2731 5460)),(9,(.B 2 [(0,(.L 634 4229)),(1,(.B 8 [(0,(.L 518 4481)),(3,(.L 518 4601)),(4,(.L 518 4593)),(5,(.L 518 4577)),(6,(.L 518 4545)),(7,(.L 518 4481)),(9,(.L 1017 4102)),(10,(.L 518 5601)),(11,(.L 518 6529)),(12,(.L 518 4481))])),(5,(.L 1562 4325)),(6,(.L 1562 4325)),(7,(.L 644 4475)),(8,(.L 772 4347)),(9,(.L 516 4227)),(10,(.B 4 [(0,(.L 618 4245)),(1,(.L 538 5349)),(2,(.L 540 4227)),(3,(.L 540 4227)),(6,(.L 602 7333)),(7,(.L 668 4451)),(8,(.L 796 4323)),(9,(.L 540 4227)),(11,(.L 1642 6293)),(12,(.L 618 4245))])),(11,(.L 634 6277)),(12,(.L 634 4229))])),(10,(.L 2751 5184)),(11,(.L 767 6144))]))])),(2,(.L 1564 4323)),(3,(.L 1564 4323)),(4,(.L 1564 4323)),(7,(.L 1692 4451)),(8,(.L 1820 4323)),(9,(.L 1564 4323)),(11,(.L 618 7317)),(12,(.L 618 5269))])),(2,(.L 636 4227)),(3,(.L 636 4227)),(4,(.L 636 4227)),(5,(.L 636 4227)),(7,(.L 764 4355)),(8,(.L 892 4227)),(9,(.L 636 4227)),(10,(.L 1660 4227)),(11,(.L 2684 4227))])),(3,(.B 3 [(0,(.B 11 [(1,(.L 1749 6186)),(2,(.L 2612 4299)),(3,(.L 1749 6186)),(4,(.L 2612 4299)),(5,(.L 2612 4299)),(7,(.L 2740 4427)),(8,(.L 2868 4299)),(9,(.L 2612 4299)),(10,(.L 3636 4299)),(12,(.L 1749 6186))])),(1,(.L 757 4106)),(2,(.B 8 [(0,(.L 526 4481)),(3,(.L 2985 5206)),(4,(.L 526 4593)),(5,(.L 526 4577)),(6,(.L 526 4545)),(7,(.L 526 4481)),(9,(.L 2985 5206)),(10,(.L 526 5601)),(11,(.L 526 6529)),(12,(.L 526 4481))])),(6,(.L 2741 4170)),(7,(.L 885 4234)),(8,(.L 757 4362)),(9,(.L 520 4341)),(10,(.L 2741 5194)),(11,(.B 5 [(0,(.L 693 6218)),(1,(.L 1749 4138)),(2,(.L 564 6283)),(3,(.L 1749 4138)),(4,(.L 564 6283)),(7,(.L 692 6475)),(8,(.L 820 6347)),(9,(.L 564 6283)),(10,(.L 1588 6347)),(12,(.L 1749 4138))])),(12,(.L 757 4106))])),(4,(.L 2733 5202)),(5,(.B 10 [(0,(.L 1693 4194)),(1,(.B 6 [(1,(.B 3 [(0,(.L 653 4194)),(1,(.L 522 4341)),(2,(.L 524 4323)),(6,(.L 586 6325)),(7,(.L 652 4467)),(8,(.L 780 4339)),(9,(.L 524 4323)),(10,(.L 1546 4341)),(11,(.L 2701 4210)),(12,(.B 12 [(2,(.L 2731 5204)),(3,(.L 757 4104)),(4,(.L 2733 5200)),(5,(.L 1566 4192)),(6,(.L 2749 4160)),(7,(.L 2859 5332)),(8,(.L 2731 5460)),(9,(.B 2 [(0,(.L 645 4194)),(1,(.B 8 [(0,(.L 518 4481)),(3,(.L 518 4489)),(4,(.L 518 4593)),(5,(.L 518 4577)),(6,(.L 518 4545)),(7,(.L 518 4481)),(9,(.L 1017 4102)),(10,(.L 518 5601)),(11,(.L 518 6529)),(12,(.L 518 4481))])),(5,(.L 1562 4325)),(6,(.L 1562 4325)),(7,(.L 644 4475)),(8,(.L 772 4347)),(9,(.L 516 4323)),(10,(.B 4 [(0,(.L 669 4194)),(1,(.L 538 5349)),(2,(.L 540 4323)),(3,(.L 540 4323)),(6,(.L 602 7333)),(7,(.L 668 4451)),(8,(.L 796 4323)),(9,(.L 540 4323)),(11,(.L 2717 5218)),(12,(.L 618 4245))])),(11,(.L 2693 4218)),(12,(.L 634 4229))])),(10,(.L 2751 5184)),(11,(.L 1695 6240))]))])),(2,(.L 1628 6307)),(3,(.L 1628 6307)),(4,(.L 1628 6307)),(5,(.L 616 5142)),(7,(.L 1756 6435)),(8,(.L 1884 6307)),(9,(.L 1628 6307)),(10,(.L 1628 6307)),(11,(.L 2664 5271))])),(2,(.L 1564 4323)),(3,(.L 1564 4323)),(4,(.L 1564 4323)),(7,(.L 1692 4451)),(8,(.L 1820 4323)),(9,(.L 1564 4323)),(11,(.L 3741 4194)),(12,(.B 6 [(1,(.L 618 5269)),(2,(.L 1628 6307)),(3,(.L 1628 6307)),(4,(.L 1628 6307)),(5,(.L 616 5269)),(7,(.L 1756 6435)),(8,(.L 1884 6307)),(9,(.L 1628 6307)),(10,(.L 1628 6307)),(11,(.L 2664 5269))]))])),(6,(.L 2749 4162)),(7,(.L 893 4226)),(8,(.L 765 4354)),(10,(.L 2749 5186)),(11,(.B 5 [(0,(.L 701 6210)),(1,(.L 554 5333)),(2,(.L 572 6275)),(3,(.L 572 6275)),(4,(.L 572 6275)),(7,(.L 700 6467)),(8,(.L 828 6339)),(9,(.L 572 6275)),(10,(.L 1596 6339)),(12,(.B 6 [(1,(.B 3 [(0,(.L 653 6210)),(1,(.L 522 4277)),(2,(.L 524 6275)),(6,(.L 586 4277)),(7,(.L 652 6451)),(8,(.L 780 6323)),(9,(.L 524 6275)),(10,(.L 1610 4277)),(11,(.L 2634 4277)),(12,(.B 10 [(0,(.L 1693 6242)),(1,(.B 11 [(1,(.L 765 6146)),(2,(.B 8 [(0,(.L 638 4481)),(3,(.L 630 4489)),(4,(.L 2606 5585)),(5,(.L 1566 4513)),(6,(.L 2622 4545)),(7,(.L 638 4481)),(9,(.L 1001 5142)),(10,(.L 2622 5569)),(11,(.L 638 6529)),(12,(.L 638 4481))])),(3,(.L 757 6154)),(4,(.L 749 7186)),(5,(.L 1757 6178)),(7,(.L 893 6274)),(8,(.L 765 6402)),(9,(.L 2600 5333)),(10,(.L 765 7170)),(12,(.L 765 6146))])),(2,(.L 1564 6307)),(3,(.L 1564 6307)),(4,(.L 1564 6307)),(7,(.L 1692 6499)),(8,(.L 1820 6371)),(9,(.L 1564 6307)),(11,(.L 618 7317)),(12,(.L 618 5269))]))])),(2,(.L 636 6275)),(3,(.L 636 6275)),(4,(.L 636 6275)),(5,(.L 636 6275)),(7,(.L 764 6403)),(8,(.L 892 6275)),(9,(.L 636 6275)),(10,(.L 1660 6275)),(11,(.B 3 [(0,(.L 653 6210)),(1,(.L 522 4277)),(2,(.L 524 6275)),(6,(.L 2632 4277)),(7,(.L 652 6451)),(8,(.L 780 6323)),(9,(.L 524 6275)),(10,(.L 3656 4277)),(11,(.L 2632 4277)),(12,(.B 10 [(0,(.L 1693 6242)),(1,(.L 2664 5271)),(2,(.L 1564 6307)),(3,(.L 1564 6307)),(4,(.L 1564 6307)),(7,(.L 1692 6499)),(8,(.L 1820 6371)),(9,(.L 1564 6307)),(11,(.B 11 [(1,(.L 765 6146)),(2,(.B 8 [(0,(.L 2686 4481)),(3,(.L 2678 4489)),(4,(.L 2606 5585)),(5,(.L 3678 4513)),(6,(.L 2622 4545)),(7,(.L 2686 4481)),(9,(.L 1001 7190)),(10,(.L 2622 5569)),(11,(.L 2985 5206)),(12,(.L 2686 4481))])),(3,(.L 757 6154)),(4,(.L 749 7186)),(5,(.L 1757 6178)),(7,(.L 893 6274)),(8,(.L 765 6402)),(9,(.L 2600 5333)),(10,(.L 765 7170)),(12,(.L 765 6146))])),(12,(.L 2664 5269))]))]))]))])),(12,(.L 765 4098))])

theorem ms_ok : maskOK 13 N0 Ms0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkTree 9 13 N0 Ms0 9 12 [] cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29978

theorem PEqualNP.Outside.L_lib_29978 :
  let N : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 5], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [2, 3], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29978.tree_sound hM PEqualNP.Outside.L_lib_29978.ms_ok 9 PEqualNP.Outside.L_lib_29978.cert [] (by intro a b h; simp at h) PEqualNP.Outside.L_lib_29978.cert_ok
