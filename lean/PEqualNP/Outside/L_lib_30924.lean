import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30924

def ok (n : ℕ) (N : List (List ℕ)) (E : List (ℕ × ℕ)) (A : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || (List.range n).any (fun w =>
    A.testBit w && (decide (w ∈ N.getD u []) || decide ((u, w) ∈ E))))

def dj (n A B : ℕ) : Bool := (List.range n).all (fun u => !(A.testBit u && B.testBit u))

theorem ex (K L : List ℕ) (hc : K.toFinset.card < L.toFinset.card) : ∃ w ∈ L, w ∉ K := by
  by_contra h
  push_neg at h
  have hs : L.toFinset ⊆ K.toFinset := fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx))
  exact absurd (Finset.card_le_card hs) (by omega)

theorem X {M N : List (List ℕ)} {n v : ℕ} (K : List ℕ)
    (hv : (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) (hK : K.toFinset.card < 3) :
    ∃ w, w ∈ M.getD v [] ∧ w ∉ K ∧ w < n ∧ w ≠ v := by
  obtain ⟨w, hw, hk⟩ := ex K (M.getD v []) (by omega)
  exact ⟨w, hw, hk, hv.2.1 w hw⟩

theorem C {M : List (List ℕ)} {v w : ℕ} {E : List (ℕ × ℕ)} (hw : w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) : ∀ a b, (a, b) ∈ (v, w) :: E → b ∈ M.getD a [] := by
  intro a b h
  rcases List.mem_cons.mp h with h | h
  · cases h; exact hw
  · exact hE a b h

def okv (n : ℕ) (N : List (List ℕ)) (E : List (ℕ × ℕ)) (A v : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || u == v || (List.range n).any (fun w =>
    A.testBit w && (decide (w ∈ N.getD u []) || decide ((u, w) ∈ E))))

theorem stepOk {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {A : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (hok : ok n N E A = true) :
    ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [] := by
  intro u hu hA
  have h1 := hok
  simp only [ok, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 u hu
  simp only [hA, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h2
  obtain ⟨w, hw, hAw, hm⟩ := h2
  exact ⟨w, hw, hAw, hm.elim (hN u hu w) (hE u w)⟩

theorem stepOkv {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {A v w : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (hw : w ∈ M.getD v []) (hwl : w < n)
    (hwA : A.testBit w = true) (hok : okv n N E A v = true) :
    ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [] := by
  intro u hu hA
  by_cases huv : u = v
  · subst huv; exact ⟨w, hwl, hwA, hw⟩
  have h1 := hok
  simp only [okv, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 u hu
  simp only [hA, Bool.not_true, Bool.false_or, beq_iff_eq, huv, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, false_or] at h2
  obtain ⟨w, hw, hAw, hm⟩ := h2
  exact ⟨w, hw, hAw, hm.elim (hN u hu w) (hE u w)⟩

theorem walk (M : List (List ℕ)) (n : ℕ) (A s0 : ℕ)
    (step : ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [])
    (hs : A.testBit s0 = true) (hs0 : s0 < n) :
    ∃ p : ℕ → ℕ, p 0 = s0 ∧ (∀ i, p i < n ∧ A.testBit (p i) = true) ∧
      ∀ i, p (i + 1) ∈ M.getD (p i) [] := by
  classical
  let f : ℕ → ℕ := fun u => if h : u < n ∧ A.testBit u = true then Classical.choose (step u h.1 h.2) else 0
  have hf : ∀ u, u < n → A.testBit u = true → f u < n ∧ A.testBit (f u) = true ∧ f u ∈ M.getD u [] := by
    intro u hu hA
    have h3 := Classical.choose_spec (step u hu hA)
    simp only [f, dif_pos (And.intro hu hA)]
    exact h3
  have inv : ∀ i, f^[i] s0 < n ∧ A.testBit (f^[i] s0) = true := by
    intro i
    induction i with
    | zero => exact ⟨hs0, hs⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hf _ ih.1 ih.2).1, (hf _ ih.1 ih.2).2.1⟩
  refine ⟨fun i => f^[i] s0, rfl, inv, fun i => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact (hf _ (inv i).1 (inv i).2).2.2

theorem G {M : List (List ℕ)} {n : ℕ} {s0 t0 A B : ℕ}
    (sA : ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [])
    (sB : ∀ u, u < n → B.testBit u = true → ∃ w, w < n ∧ B.testBit w = true ∧ w ∈ M.getD u [])
    (hall : (dj n A B && A.testBit s0 && B.testBit t0 && decide (s0 < n) && decide (t0 < n)) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, h4⟩ := hall
  obtain ⟨p, hp0, hpA, hpM⟩ := walk M n A s0 sA h1 h3
  obtain ⟨q, hq0, hqB, hqM⟩ := walk M n B t0 sB h2 h4
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpM i, hqM i⟩, fun i j hij => ?_⟩
  simp only [dj, List.all_eq_true, List.mem_range] at hd
  have h5 := hd (p i) (hpA i).1
  have h6 := (hpA i).2
  have h7 := (hqB j).2
  rw [hij] at h5 h6
  simp [h6, h7] at h5

theorem F {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (A B : ℕ)
    (hall : (ok n N E A && ok n N E B && (dj n A B && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n))) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true] at hall
  exact G (stepOk hN hE hall.1.1) (stepOk hN hE hall.1.2) (by simpa only [Bool.and_eq_true] using hall.2)

theorem FA {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 v w : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (hw : w ∈ M.getD v []) (hwl : w < n) (A B : ℕ)
    (hwA : A.testBit w = true)
    (hall : (okv n N E A v && ok n N E B && (dj n A B && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n))) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true] at hall
  exact G (stepOkv hN hE hw hwl hwA hall.1.1) (stepOk hN hE hall.1.2) (by simpa only [Bool.and_eq_true] using hall.2)

theorem FB {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 v w : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (hw : w ∈ M.getD v []) (hwl : w < n) (A B : ℕ)
    (hwB : B.testBit w = true)
    (hall : (ok n N E A && okv n N E B v && (dj n A B && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n))) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true] at hall
  exact G (stepOk hN hE hall.1.1) (stepOkv hN hE hw hwl hwB hall.1.2) (by simpa only [Bool.and_eq_true] using hall.2)

end PEqualNP.Outside.L_lib_30924

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open PEqualNP.Outside.L_lib_30924 in
theorem PEqualNP.Outside.L_lib_30924 : (let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 8], [8, 9], [0, 10], [9, 11], [11, 12], [0, 1], [12, 13], [13, 14], [7, 14], [7, 10]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 15 → ∀ w ∈ ([[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 8], [8, 9], [0, 10], [9, 11], [11, 12], [0, 1], [12, 13], [13, 14], [7, 14], [7, 10]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, m, k, l, e⟩ := X [0, 10] (hM 7 (by norm_num)) (by decide)
  by_cases a0 : Nat.testBit 10666 w = true
  · exact FA hN hE m l 10666 22101 a0 (by decide +kernel)
  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [1, 2] (hM 0 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 129 w = true
    · exact FA hN hE m l 129 27946 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 10665 w = true
    · exact FA hN hE m l 10665 22102 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 1025 w = true
    · exact FB hN hE m l 31742 1025 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 17409 w = true
    · exact FB hN hE m l 15358 17409 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 21505 w = true
    · exact FB hN hE m l 11262 21505 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 22017 w = true
    · exact FB hN hE m l 10750 22017 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 22081 w = true
    · exact FB hN hE m l 10686 22081 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 22097 w = true
    · exact FB hN hE m l 10668 22097 a7 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [3, 4] (hM 2 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 133 w = true
    · exact FA hN hE m l 133 32634 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 1030 w = true
    · exact FB hN hE m l 21200 1030 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 22086 w = true
    · exact FB hN hE m l 10672 22086 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 8325 w = true
    · exact FA hN hE m l 8325 24442 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 10373 w = true
    · exact FA hN hE m l 10373 22362 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 10661 w = true
    · exact FA hN hE m l 10661 22106 a5 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 4 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 149 w = true
    · exact FA hN hE m l 149 32618 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 1050 w = true
    · exact FB hN hE m l 21184 1050 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 22042 w = true
    · exact FB hN hE m l 10688 22042 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 8341 w = true
    · exact FA hN hE m l 8341 24170 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 10645 w = true
    · exact FA hN hE m l 10645 22122 a4 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [8, 9] (hM 6 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 213 w = true
    · exact FA hN hE m l 213 32554 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 1130 w = true
    · exact FB hN hE m l 21120 1130 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 10453 w = true
    · exact FA hN hE m l 10453 22314 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 17514 w = true
    · exact FB hN hE m l 12928 17514 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 21610 w = true
    · exact FB hN hE m l 10880 21610 a4 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [11, 12] (hM 9 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 725 w = true
    · exact FA hN hE m l 725 32042 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 1834 w = true
    · exact FB hN hE m l 20608 1834 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 8917 w = true
    · exact FA hN hE m l 8917 23850 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 18218 w = true
    · exact FB hN hE m l 12416 18218 a3 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [13, 14] (hM 12 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 4821 w = true
    · exact FA hN hE m l 4821 27946 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 7466 w = true
    · exact FB hN hE m l 16512 7466 a1 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
