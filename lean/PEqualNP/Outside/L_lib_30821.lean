import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30821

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

end PEqualNP.Outside.L_lib_30821

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open PEqualNP.Outside.L_lib_30821 in
theorem PEqualNP.Outside.L_lib_30821 : (let N : List (List ℕ) := [[1, 7], [2, 3, 19], [3, 4], [4, 11], [5, 14], [6, 15], [0, 16], [1, 8], [2, 9, 19], [1, 10], [1, 2, 19], [4, 12], [5, 13], [4, 5], [5, 6], [0, 6], [0, 17], [1, 18], [0, 1], [3, 4]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 20 → ∀ w ∈ ([[1, 7], [2, 3, 19], [3, 4], [4, 11], [5, 14], [6, 15], [0, 16], [1, 8], [2, 9, 19], [1, 10], [1, 2, 19], [4, 12], [5, 13], [4, 5], [5, 6], [0, 6], [0, 17], [1, 18], [0, 1], [3, 4]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, m, k, l, e⟩ := X [0, 6] (hM 15 (by norm_num)) (by decide)
  by_cases a0 : Nat.testBit 1031210 w = true
  · exact FB hN hE m l 16853 1031210 a0 (by decide +kernel)
  by_cases a1 : Nat.testBit 1031722 w = true
  · exact FB hN hE m l 16853 1031722 a1 (by decide +kernel)
  by_cases a2 : Nat.testBit 506926 w = true
  · exact FB hN hE m l 541137 506926 a2 (by decide +kernel)
  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 998410 w = true
    · exact FB hN hE m l 501 998410 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 14797 w = true
    · exact FA hN hE m l 14797 1033266 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 16333 w = true
    · exact FA hN hE m l 16333 1032242 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 31181 w = true
    · exact FA hN hE m l 31181 1016882 a3 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [5, 13] (hM 12 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 990218 w = true
      · exact FB hN hE m l 25077 990218 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 6605 w = true
      · exact FA hN hE m l 6605 1041458 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 8141 w = true
      · exact FA hN hE m l 8141 1040434 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 22989 w = true
      · exact FA hN hE m l 22989 1025074 a3 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [6, 15] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 1000498 w = true
        · exact FB hN hE m l 47565 1000498 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 1001010 w = true
        · exact FB hN hE m l 47565 1001010 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 998442 w = true
        · exact FB hN hE m l 16853 998442 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 476214 w = true
        · exact FB hN hE m l 571849 476214 a3 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 61504 w = true
          · exact FA hN hE m l 61504 987071 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 63552 w = true
          · exact FA hN hE m l 63552 985023 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 47176 w = true
          · exact FA hN hE m l 47176 1001399 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 901033 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 262262 w = true
          · exact FA hN hE m l 262262 638857 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 542290 w = true
          · exact FA hN hE m l 542290 506285 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 61504 w = true
          · exact FA hN hE m l 61504 987071 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 63552 w = true
          · exact FA hN hE m l 63552 985023 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 47176 w = true
          · exact FA hN hE m l 47176 1001399 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 901033 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 262262 w = true
          · exact FA hN hE m l 262262 638857 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 542290 w = true
          · exact FA hN hE m l 542290 506285 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 61504 w = true
          · exact FA hN hE m l 61504 987071 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 63552 w = true
          · exact FA hN hE m l 63552 985023 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 47176 w = true
          · exact FA hN hE m l 47176 1001399 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 901033 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 262262 w = true
          · exact FA hN hE m l 262262 638857 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 542290 w = true
          · exact FA hN hE m l 542290 506285 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [6, 15] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 1008690 w = true
        · exact FB hN hE m l 39373 1008690 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 1009202 w = true
        · exact FB hN hE m l 39373 1009202 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 998442 w = true
        · exact FB hN hE m l 16853 998442 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 484406 w = true
        · exact FB hN hE m l 563657 484406 a3 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 53312 w = true
          · exact FA hN hE m l 53312 995263 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 55360 w = true
          · exact FA hN hE m l 55360 993215 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 38984 w = true
          · exact FA hN hE m l 38984 1009591 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 901033 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 262262 w = true
          · exact FA hN hE m l 262262 630665 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 542290 w = true
          · exact FA hN hE m l 542290 506285 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 53312 w = true
          · exact FA hN hE m l 53312 995263 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 55360 w = true
          · exact FA hN hE m l 55360 993215 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 38984 w = true
          · exact FA hN hE m l 38984 1009591 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 901033 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 262262 w = true
          · exact FA hN hE m l 262262 630665 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 542290 w = true
          · exact FA hN hE m l 542290 506285 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 53312 w = true
          · exact FA hN hE m l 53312 995263 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 55360 w = true
          · exact FA hN hE m l 55360 993215 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 38984 w = true
          · exact FA hN hE m l 38984 1009591 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 901033 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 262262 w = true
          · exact FA hN hE m l 262262 630665 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 542290 w = true
          · exact FA hN hE m l 542290 506285 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 18 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 458752 w = true
    · exact FB hN hE m l 589823 458752 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 1032104 w = true
    · exact FB hN hE m l 16471 1032104 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 499628 w = true
    · exact FB hN hE m l 540755 499628 a2 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 998410 w = true
      · exact FB hN hE m l 501 998410 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 14415 w = true
      · exact FA hN hE m l 14415 1034160 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 15951 w = true
      · exact FA hN hE m l 15951 1032624 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 30795 w = true
      · exact FA hN hE m l 30795 1017780 a3 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 14796 w = true
        · exact FA hN hE m l 14796 1033779 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 15820 w = true
        · exact FA hN hE m l 15820 1032755 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 16332 w = true
        · exact FA hN hE m l 16332 1032243 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 96 w = true
        · exact FA hN hE m l 96 1032077 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 118 w = true
        · exact FA hN hE m l 118 1032073 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 16448 w = true
        · exact FA hN hE m l 16448 1032127 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 49264 w = true
        · exact FA hN hE m l 49264 999311 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 147542 w = true
        · exact FA hN hE m l 147542 901033 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 278608 w = true
        · exact FA hN hE m l 278608 769966 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 539080 w = true
        · exact FA hN hE m l 539080 509495 a9 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 14668 w = true
        · exact FA hN hE m l 14668 1033267 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 14796 w = true
        · exact FA hN hE m l 14796 1033779 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 15820 w = true
        · exact FA hN hE m l 15820 1032755 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 16332 w = true
        · exact FA hN hE m l 16332 1032243 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 96 w = true
        · exact FA hN hE m l 96 1031951 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 118 w = true
        · exact FA hN hE m l 118 1032073 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 16448 w = true
        · exact FA hN hE m l 16448 1032127 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 49264 w = true
        · exact FA hN hE m l 49264 999311 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 147542 w = true
        · exact FA hN hE m l 147542 901033 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 278608 w = true
        · exact FA hN hE m l 278608 769966 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 538952 w = true
        · exact FA hN hE m l 538952 509623 a10 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [6, 15] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 458800 w = true
        · exact FB hN hE m l 589775 458800 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 983088 w = true
        · exact FB hN hE m l 65487 983088 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 475184 w = true
        · exact FB hN hE m l 573391 475184 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 984112 w = true
        · exact FB hN hE m l 64463 984112 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 984624 w = true
        · exact FB hN hE m l 63951 984624 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 983344 w = true
        · exact FB hN hE m l 65231 983344 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 983472 w = true
        · exact FB hN hE m l 65103 983472 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 1001396 w = true
        · exact FB hN hE m l 47179 1001396 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 1000498 w = true
        · exact FB hN hE m l 47565 1000498 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 990250 w = true
        · exact FB hN hE m l 57813 990250 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 998442 w = true
        · exact FB hN hE m l 16853 998442 a10 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 61504 w = true
          · exact FA hN hE m l 61504 987071 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 63552 w = true
          · exact FA hN hE m l 63552 985023 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 47176 w = true
          · exact FA hN hE m l 47176 1001399 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 901033 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 278608 w = true
          · exact FA hN hE m l 278608 769966 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 542548 w = true
          · exact FA hN hE m l 542548 506027 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [1, 18] (hM 17 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 196608 w = true
      · exact FB hN hE m l 851967 196608 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 761768 w = true
      · exact FB hN hE m l 24663 761768 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 769960 w = true
      · exact FB hN hE m l 16471 769960 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 235948 w = true
      · exact FB hN hE m l 540755 235948 a3 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [6, 15] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 998442 w = true
        · exact FB hN hE m l 49621 998442 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 998954 w = true
        · exact FB hN hE m l 49621 998954 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 474158 w = true
        · exact FB hN hE m l 573905 474158 a2 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49216 w = true
          · exact FA hN hE m l 49216 987071 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 892841 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 757695 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 542676 w = true
          · exact FA hN hE m l 542676 202795 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14408 w = true
            · exact FA hN hE m l 14408 65591 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 65591 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 65591 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 14668 w = true
            · exact FA hN hE m l 14668 1033906 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 65 w = true
              · exact FA hN hE m l 65 1048510 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8257 w = true
              · exact FA hN hE m l 8257 1040318 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12353 w = true
              · exact FA hN hE m l 12353 1036222 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14401 w = true
              · exact FA hN hE m l 14401 1034174 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14409 w = true
              · exact FA hN hE m l 14409 1034166 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14413 w = true
              · exact FA hN hE m l 14413 1034162 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 14669 w = true
              · exact FA hN hE m l 14669 1033906 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 15437 w = true
              · exact FA hN hE m l 15437 1033138 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 15949 w = true
              · exact FA hN hE m l 15949 1032626 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16449 w = true
              · exact FA hN hE m l 16449 1032126 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 16465 w = true
              · exact FA hN hE m l 16465 1032110 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 290881 w = true
              · exact FA hN hE m l 290881 757694 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 555081 w = true
              · exact FA hN hE m l 555081 493494 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 65537 w = true
              · exact FB hN hE m l 983038 65537 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 196609 w = true
              · exact FB hN hE m l 851966 196609 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 98305 w = true
              · exact FB hN hE m l 950270 98305 a15 (by decide +kernel)
              by_cases a16 : Nat.testBit 65569 w = true
              · exact FB hN hE m l 983006 65569 a16 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1048478 w = true
            · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1048479 w = true
            · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16885 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14400 w = true
            · exact FA hN hE m l 14400 1034174 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14668 w = true
            · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 63560 w = true
            · exact FA hN hE m l 63560 985015 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 65 w = true
              · exact FA hN hE m l 65 1048510 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8257 w = true
              · exact FA hN hE m l 8257 1040318 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12353 w = true
              · exact FA hN hE m l 12353 1036222 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14401 w = true
              · exact FA hN hE m l 14401 1034174 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14409 w = true
              · exact FA hN hE m l 14409 1034166 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14413 w = true
              · exact FA hN hE m l 14413 1034162 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 14669 w = true
              · exact FA hN hE m l 14669 1033906 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 15437 w = true
              · exact FA hN hE m l 15437 1033138 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 15949 w = true
              · exact FA hN hE m l 15949 1032626 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16449 w = true
              · exact FA hN hE m l 16449 1032126 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 16465 w = true
              · exact FA hN hE m l 16465 1032110 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 290881 w = true
              · exact FA hN hE m l 290881 757694 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 555081 w = true
              · exact FA hN hE m l 555081 493494 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 65537 w = true
              · exact FB hN hE m l 983038 65537 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 196609 w = true
              · exact FB hN hE m l 851966 196609 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 98305 w = true
              · exact FB hN hE m l 950270 98305 a15 (by decide +kernel)
              by_cases a16 : Nat.testBit 65569 w = true
              · exact FB hN hE m l 983006 65569 a16 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1044382 w = true
            · exact FB hN hE m l 4192 1044382 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1044383 w = true
            · exact FB hN hE m l 4192 1044383 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 998922 w = true
              · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 12352 w = true
              · exact FA hN hE m l 12352 1036222 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 14668 w = true
              · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14796 w = true
              · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 28736 w = true
              · exact FA hN hE m l 28736 1019838 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 63560 w = true
              · exact FA hN hE m l 63560 985015 a5 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 65 w = true
                · exact FA hN hE m l 65 1048510 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 262209 w = true
                · exact FA hN hE m l 262209 749586 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 97 w = true
                · exact FA hN hE m l 97 1048478 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 8257 w = true
                · exact FA hN hE m l 8257 1040302 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 12353 w = true
                · exact FA hN hE m l 12353 1034174 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 14669 w = true
                · exact FA hN hE m l 14669 1033906 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15437 w = true
                · exact FA hN hE m l 15437 1033138 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 15949 w = true
                · exact FA hN hE m l 15949 1032626 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 24657 w = true
                · exact FA hN hE m l 24657 1023918 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 32865 w = true
                · exact FA hN hE m l 32865 1015710 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 538697 w = true
                · exact FA hN hE m l 538697 509878 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 65537 w = true
                · exact FB hN hE m l 983038 65537 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 196609 w = true
                · exact FB hN hE m l 851966 196609 a12 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 47565 w = true
          · exact FA hN hE m l 47565 1000498 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 998410 w = true
          · exact FB hN hE m l 33269 998410 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 49101 w = true
          · exact FA hN hE m l 49101 999474 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 63949 w = true
          · exact FA hN hE m l 63949 984114 a3 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49216 w = true
          · exact FA hN hE m l 49216 987071 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 892841 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 757695 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 542676 w = true
          · exact FA hN hE m l 542676 235563 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14408 w = true
            · exact FA hN hE m l 14408 1034166 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14668 w = true
            · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 1001398 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 65 w = true
              · exact FA hN hE m l 65 1048510 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8257 w = true
              · exact FA hN hE m l 8257 1040318 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12353 w = true
              · exact FA hN hE m l 12353 1036222 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14401 w = true
              · exact FA hN hE m l 14401 1034174 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14409 w = true
              · exact FA hN hE m l 14409 1034166 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14413 w = true
              · exact FA hN hE m l 14413 1034162 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 14669 w = true
              · exact FA hN hE m l 14669 1033906 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 15437 w = true
              · exact FA hN hE m l 15437 1033138 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 15949 w = true
              · exact FA hN hE m l 15949 1032626 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16449 w = true
              · exact FA hN hE m l 16449 1032126 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 16465 w = true
              · exact FA hN hE m l 16465 1032110 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 61505 w = true
              · exact FA hN hE m l 61505 987070 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 290881 w = true
              · exact FA hN hE m l 290881 757694 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 555081 w = true
              · exact FA hN hE m l 555081 493494 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 65537 w = true
              · exact FB hN hE m l 983038 65537 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 196609 w = true
              · exact FB hN hE m l 851966 196609 a15 (by decide +kernel)
              by_cases a16 : Nat.testBit 98337 w = true
              · exact FB hN hE m l 950238 98337 a16 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1048478 w = true
            · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1048479 w = true
            · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16885 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14400 w = true
            · exact FA hN hE m l 14400 1034174 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14668 w = true
            · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 47168 w = true
            · exact FA hN hE m l 47168 1001406 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 65 w = true
              · exact FA hN hE m l 65 1048510 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8257 w = true
              · exact FA hN hE m l 8257 1040318 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12353 w = true
              · exact FA hN hE m l 12353 1036222 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14401 w = true
              · exact FA hN hE m l 14401 1034174 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14409 w = true
              · exact FA hN hE m l 14409 1034166 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14413 w = true
              · exact FA hN hE m l 14413 1034162 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 14669 w = true
              · exact FA hN hE m l 14669 1033906 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 15437 w = true
              · exact FA hN hE m l 15437 1033138 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 15949 w = true
              · exact FA hN hE m l 15949 1032626 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16449 w = true
              · exact FA hN hE m l 16449 1032126 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 16465 w = true
              · exact FA hN hE m l 16465 1032110 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 61505 w = true
              · exact FA hN hE m l 61505 987070 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 290881 w = true
              · exact FA hN hE m l 290881 757694 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 555081 w = true
              · exact FA hN hE m l 555081 493494 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 65537 w = true
              · exact FB hN hE m l 983038 65537 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 196609 w = true
              · exact FB hN hE m l 851966 196609 a15 (by decide +kernel)
              by_cases a16 : Nat.testBit 98337 w = true
              · exact FB hN hE m l 950238 98337 a16 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1044382 w = true
            · exact FB hN hE m l 4192 1044382 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1044383 w = true
            · exact FB hN hE m l 4192 1044383 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 998922 w = true
              · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 12352 w = true
              · exact FA hN hE m l 12352 1036222 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 14668 w = true
              · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14796 w = true
              · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 28736 w = true
              · exact FA hN hE m l 28736 1019838 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 45120 w = true
              · exact FA hN hE m l 45120 1003454 a5 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 65 w = true
                · exact FA hN hE m l 65 1048510 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 262209 w = true
                · exact FA hN hE m l 262209 749586 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 97 w = true
                · exact FA hN hE m l 97 1048478 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 8257 w = true
                · exact FA hN hE m l 8257 1034174 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 12353 w = true
                · exact FA hN hE m l 12353 1034174 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 14669 w = true
                · exact FA hN hE m l 14669 1033906 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15437 w = true
                · exact FA hN hE m l 15437 1033138 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 15949 w = true
                · exact FA hN hE m l 15949 1032626 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 24657 w = true
                · exact FA hN hE m l 24657 1023918 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 32833 w = true
                · exact FA hN hE m l 32833 1015742 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 538697 w = true
                · exact FA hN hE m l 538697 509878 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 65537 w = true
                · exact FB hN hE m l 983038 65537 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 196609 w = true
                · exact FB hN hE m l 851966 196609 a12 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49216 w = true
          · exact FA hN hE m l 49216 987071 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 892841 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 757695 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 542676 w = true
          · exact FA hN hE m l 542676 235563 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14408 w = true
            · exact FA hN hE m l 14408 1034166 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14668 w = true
            · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 1001398 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 991022 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 24769 w = true
              · exact FA hN hE m l 24769 991022 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 41153 w = true
              · exact FA hN hE m l 41153 991022 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 24785 w = true
              · exact FA hN hE m l 24785 991022 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 24789 w = true
              · exact FA hN hE m l 24789 991018 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 25813 w = true
              · exact FA hN hE m l 25813 989994 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 26325 w = true
              · exact FA hN hE m l 26325 989482 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 986942 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 984894 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 984886 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 325833 w = true
              · exact FA hN hE m l 325833 722742 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 835793 w = true
              · exact FA hN hE m l 835793 211754 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 120 65665 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 229537 w = true
              · exact FB hN hE m l 19290 229537 a13 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1048478 w = true
            · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1048479 w = true
            · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16885 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14400 w = true
            · exact FA hN hE m l 14400 1034174 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14668 w = true
            · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 47168 w = true
            · exact FA hN hE m l 47168 1001406 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 30921 w = true
              · exact FA hN hE m l 30921 984886 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 63689 w = true
              · exact FA hN hE m l 63689 984886 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 30925 w = true
              · exact FA hN hE m l 30925 984882 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 31949 w = true
              · exact FA hN hE m l 31949 983858 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 32461 w = true
              · exact FA hN hE m l 32461 983346 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 999214 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 325825 w = true
              · exact FA hN hE m l 325825 722750 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 850121 w = true
              · exact FA hN hE m l 850121 198454 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 2160 65665 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 229537 w = true
              · exact FB hN hE m l 20310 229537 a9 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1044382 w = true
            · exact FB hN hE m l 4192 1044382 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1044383 w = true
            · exact FB hN hE m l 4192 1044383 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 998922 w = true
              · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 12352 w = true
              · exact FA hN hE m l 12352 1036222 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 14668 w = true
              · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14796 w = true
              · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 28736 w = true
              · exact FA hN hE m l 28736 1019838 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 45120 w = true
              · exact FA hN hE m l 45120 1003454 a5 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 30913 w = true
                · exact FA hN hE m l 30913 984894 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 63681 w = true
                · exact FA hN hE m l 63681 984894 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 30921 w = true
                · exact FA hN hE m l 30921 984886 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 30925 w = true
                · exact FA hN hE m l 30925 984882 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 31949 w = true
                · exact FA hN hE m l 31949 983858 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 32461 w = true
                · exact FA hN hE m l 32461 983346 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 225 w = true
                · exact FA hN hE m l 225 1013534 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 49361 w = true
                · exact FA hN hE m l 49361 999214 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 293057 w = true
                · exact FA hN hE m l 293057 722750 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 817353 w = true
                · exact FA hN hE m l 817353 198454 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 65665 w = true
                · exact FB hN hE m l 4192 65665 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 196737 w = true
                · exact FB hN hE m l 4192 196737 a11 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 47565 w = true
          · exact FA hN hE m l 47565 1000498 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 998410 w = true
          · exact FB hN hE m l 33269 998410 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 49101 w = true
          · exact FA hN hE m l 49101 999474 a2 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16448 w = true
            · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 16464 w = true
            · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 16468 w = true
            · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 16470 w = true
            · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 16852 w = true
            · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 16982 w = true
            · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 17492 w = true
            · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 24656 w = true
            · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 30784 w = true
            · exact FA hN hE m l 30784 1017791 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017783 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 32832 w = true
            · exact FA hN hE m l 32832 1003455 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 161870 w = true
            · exact FA hN hE m l 161870 886705 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 290880 w = true
            · exact FA hN hE m l 290880 757695 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 555080 w = true
            · exact FA hN hE m l 555080 493495 a13 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 1048478 w = true
              · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 1048479 w = true
              · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 998922 w = true
        · exact FB hN hE m l 49653 998922 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 14415 w = true
        · exact FA hN hE m l 14415 772016 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 30795 w = true
        · exact FA hN hE m l 30795 755636 a2 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 14796 w = true
          · exact FA hN hE m l 14796 1033779 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 15820 w = true
          · exact FA hN hE m l 15820 1032755 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16332 w = true
          · exact FA hN hE m l 16332 1032243 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032125 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032109 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 49264 w = true
          · exact FA hN hE m l 49264 999311 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 147536 w = true
          · exact FA hN hE m l 147536 901037 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 262208 w = true
          · exact FA hN hE m l 262208 786367 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 539080 w = true
          · exact FA hN hE m l 539080 509495 a10 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 14668 w = true
          · exact FA hN hE m l 14668 1033267 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 14796 w = true
          · exact FA hN hE m l 14796 1033779 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 15820 w = true
          · exact FA hN hE m l 15820 1032755 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16332 w = true
          · exact FA hN hE m l 16332 1032243 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032125 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032109 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49264 w = true
          · exact FA hN hE m l 49264 999311 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147536 w = true
          · exact FA hN hE m l 147536 901037 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 262208 w = true
          · exact FA hN hE m l 262208 786367 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 538952 w = true
          · exact FA hN hE m l 538952 509623 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [6, 15] (hM 5 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 196656 w = true
          · exact FB hN hE m l 851919 196656 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 720944 w = true
          · exact FB hN hE m l 327631 720944 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 213040 w = true
          · exact FB hN hE m l 835535 213040 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 721968 w = true
          · exact FB hN hE m l 326607 721968 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 722480 w = true
          · exact FB hN hE m l 326095 722480 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 721200 w = true
          · exact FB hN hE m l 327375 721200 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 721328 w = true
          · exact FB hN hE m l 327247 721328 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 1000498 w = true
          · exact FB hN hE m l 47565 1000498 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 998442 w = true
          · exact FB hN hE m l 49621 998442 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 196660 w = true
          · exact FB hN hE m l 851915 196660 a9 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16448 w = true
            · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 16464 w = true
            · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 16468 w = true
            · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 16470 w = true
            · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 16852 w = true
            · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 16982 w = true
            · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 17492 w = true
            · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 24656 w = true
            · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 16496 w = true
            · exact FA hN hE m l 16496 1032079 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 61504 w = true
            · exact FA hN hE m l 61504 987071 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 63552 w = true
            · exact FA hN hE m l 63552 985023 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 1001399 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 147536 w = true
            · exact FA hN hE m l 147536 901037 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 262208 w = true
            · exact FA hN hE m l 262208 786367 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 542548 w = true
            · exact FA hN hE m l 542548 506027 a14 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [6, 15] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 998442 w = true
        · exact FB hN hE m l 49621 998442 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 998954 w = true
        · exact FB hN hE m l 49621 998954 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 474158 w = true
        · exact FB hN hE m l 573905 474158 a2 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49216 w = true
          · exact FA hN hE m l 49216 987071 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147520 w = true
          · exact FA hN hE m l 147520 888767 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 757695 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 542676 w = true
          · exact FA hN hE m l 542676 202795 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14408 w = true
            · exact FA hN hE m l 14408 65591 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 65591 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 65591 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 14668 w = true
            · exact FA hN hE m l 14668 1033906 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 65 w = true
              · exact FA hN hE m l 65 1048510 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8257 w = true
              · exact FA hN hE m l 8257 1040318 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12353 w = true
              · exact FA hN hE m l 12353 1036222 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14401 w = true
              · exact FA hN hE m l 14401 1034174 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14409 w = true
              · exact FA hN hE m l 14409 1034166 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14413 w = true
              · exact FA hN hE m l 14413 1034162 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 14669 w = true
              · exact FA hN hE m l 14669 1033906 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 15437 w = true
              · exact FA hN hE m l 15437 1033138 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 15949 w = true
              · exact FA hN hE m l 15949 1032626 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16449 w = true
              · exact FA hN hE m l 16449 1032126 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 16465 w = true
              · exact FA hN hE m l 16465 1032110 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 290881 w = true
              · exact FA hN hE m l 290881 757694 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 555081 w = true
              · exact FA hN hE m l 555081 493494 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 65537 w = true
              · exact FB hN hE m l 983038 65537 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 458753 w = true
              · exact FB hN hE m l 589822 458753 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 98305 w = true
              · exact FB hN hE m l 950270 98305 a15 (by decide +kernel)
              by_cases a16 : Nat.testBit 65569 w = true
              · exact FB hN hE m l 983006 65569 a16 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1048478 w = true
            · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1048479 w = true
            · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16885 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14400 w = true
            · exact FA hN hE m l 14400 1034174 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14668 w = true
            · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 63560 w = true
            · exact FA hN hE m l 63560 985015 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 65 w = true
              · exact FA hN hE m l 65 1048510 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8257 w = true
              · exact FA hN hE m l 8257 1040318 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12353 w = true
              · exact FA hN hE m l 12353 1036222 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14401 w = true
              · exact FA hN hE m l 14401 1034174 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14409 w = true
              · exact FA hN hE m l 14409 1034166 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14413 w = true
              · exact FA hN hE m l 14413 1034162 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 14669 w = true
              · exact FA hN hE m l 14669 1033906 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 15437 w = true
              · exact FA hN hE m l 15437 1033138 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 15949 w = true
              · exact FA hN hE m l 15949 1032626 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16449 w = true
              · exact FA hN hE m l 16449 1032126 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 16465 w = true
              · exact FA hN hE m l 16465 1032110 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 290881 w = true
              · exact FA hN hE m l 290881 757694 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 555081 w = true
              · exact FA hN hE m l 555081 493494 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 65537 w = true
              · exact FB hN hE m l 983038 65537 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 458753 w = true
              · exact FB hN hE m l 589822 458753 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 98305 w = true
              · exact FB hN hE m l 950270 98305 a15 (by decide +kernel)
              by_cases a16 : Nat.testBit 65569 w = true
              · exact FB hN hE m l 983006 65569 a16 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1044382 w = true
            · exact FB hN hE m l 4192 1044382 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1044383 w = true
            · exact FB hN hE m l 4192 1044383 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 998922 w = true
              · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 12352 w = true
              · exact FA hN hE m l 12352 1036222 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 14668 w = true
              · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14796 w = true
              · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 28736 w = true
              · exact FA hN hE m l 28736 1019838 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 63560 w = true
              · exact FA hN hE m l 63560 985015 a5 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 65 w = true
                · exact FA hN hE m l 65 1048510 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 262209 w = true
                · exact FA hN hE m l 262209 749586 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 97 w = true
                · exact FA hN hE m l 97 1048478 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 8257 w = true
                · exact FA hN hE m l 8257 1040302 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 12353 w = true
                · exact FA hN hE m l 12353 1034174 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 14669 w = true
                · exact FA hN hE m l 14669 1033906 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15437 w = true
                · exact FA hN hE m l 15437 1033138 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 15949 w = true
                · exact FA hN hE m l 15949 1032626 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 24657 w = true
                · exact FA hN hE m l 24657 1023918 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 32865 w = true
                · exact FA hN hE m l 32865 1015710 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 538697 w = true
                · exact FA hN hE m l 538697 509878 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 65537 w = true
                · exact FB hN hE m l 983038 65537 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 458753 w = true
                · exact FB hN hE m l 589822 458753 a12 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 47565 w = true
          · exact FA hN hE m l 47565 1000498 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 998410 w = true
          · exact FB hN hE m l 33269 998410 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 49101 w = true
          · exact FA hN hE m l 49101 999474 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 63949 w = true
          · exact FA hN hE m l 63949 984114 a3 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49216 w = true
          · exact FA hN hE m l 49216 987071 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147520 w = true
          · exact FA hN hE m l 147520 888767 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 757695 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 542676 w = true
          · exact FA hN hE m l 542676 235563 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14408 w = true
            · exact FA hN hE m l 14408 1034166 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14668 w = true
            · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 1001398 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 65 w = true
              · exact FA hN hE m l 65 1048510 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8257 w = true
              · exact FA hN hE m l 8257 1040318 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12353 w = true
              · exact FA hN hE m l 12353 1036222 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14401 w = true
              · exact FA hN hE m l 14401 1034174 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14409 w = true
              · exact FA hN hE m l 14409 1034166 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14413 w = true
              · exact FA hN hE m l 14413 1034162 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 14669 w = true
              · exact FA hN hE m l 14669 1033906 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 15437 w = true
              · exact FA hN hE m l 15437 1033138 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 15949 w = true
              · exact FA hN hE m l 15949 1032626 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16449 w = true
              · exact FA hN hE m l 16449 1032126 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 16465 w = true
              · exact FA hN hE m l 16465 1032110 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 61505 w = true
              · exact FA hN hE m l 61505 987070 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 290881 w = true
              · exact FA hN hE m l 290881 757694 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 555081 w = true
              · exact FA hN hE m l 555081 493494 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 65537 w = true
              · exact FB hN hE m l 983038 65537 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 458753 w = true
              · exact FB hN hE m l 589822 458753 a15 (by decide +kernel)
              by_cases a16 : Nat.testBit 98337 w = true
              · exact FB hN hE m l 950238 98337 a16 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1048478 w = true
            · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1048479 w = true
            · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16885 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14400 w = true
            · exact FA hN hE m l 14400 1034174 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14668 w = true
            · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 47168 w = true
            · exact FA hN hE m l 47168 1001406 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 65 w = true
              · exact FA hN hE m l 65 1048510 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8257 w = true
              · exact FA hN hE m l 8257 1040318 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12353 w = true
              · exact FA hN hE m l 12353 1036222 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14401 w = true
              · exact FA hN hE m l 14401 1034174 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14409 w = true
              · exact FA hN hE m l 14409 1034166 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14413 w = true
              · exact FA hN hE m l 14413 1034162 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 14669 w = true
              · exact FA hN hE m l 14669 1033906 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 15437 w = true
              · exact FA hN hE m l 15437 1033138 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 15949 w = true
              · exact FA hN hE m l 15949 1032626 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16449 w = true
              · exact FA hN hE m l 16449 1032126 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 16465 w = true
              · exact FA hN hE m l 16465 1032110 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 61505 w = true
              · exact FA hN hE m l 61505 987070 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 290881 w = true
              · exact FA hN hE m l 290881 757694 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 555081 w = true
              · exact FA hN hE m l 555081 493494 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 65537 w = true
              · exact FB hN hE m l 983038 65537 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 458753 w = true
              · exact FB hN hE m l 589822 458753 a15 (by decide +kernel)
              by_cases a16 : Nat.testBit 98337 w = true
              · exact FB hN hE m l 950238 98337 a16 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1044382 w = true
            · exact FB hN hE m l 4192 1044382 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1044383 w = true
            · exact FB hN hE m l 4192 1044383 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 998922 w = true
              · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 12352 w = true
              · exact FA hN hE m l 12352 1036222 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 14668 w = true
              · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14796 w = true
              · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 28736 w = true
              · exact FA hN hE m l 28736 1019838 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 45120 w = true
              · exact FA hN hE m l 45120 1003454 a5 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 65 w = true
                · exact FA hN hE m l 65 1048510 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 262209 w = true
                · exact FA hN hE m l 262209 749586 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 97 w = true
                · exact FA hN hE m l 97 1048478 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 8257 w = true
                · exact FA hN hE m l 8257 1034174 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 12353 w = true
                · exact FA hN hE m l 12353 1034174 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 14669 w = true
                · exact FA hN hE m l 14669 1033906 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15437 w = true
                · exact FA hN hE m l 15437 1033138 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 15949 w = true
                · exact FA hN hE m l 15949 1032626 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 24657 w = true
                · exact FA hN hE m l 24657 1023918 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 32833 w = true
                · exact FA hN hE m l 32833 1015742 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 538697 w = true
                · exact FA hN hE m l 538697 509878 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 65537 w = true
                · exact FB hN hE m l 983038 65537 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 458753 w = true
                · exact FB hN hE m l 589822 458753 a12 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49216 w = true
          · exact FA hN hE m l 49216 987071 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147520 w = true
          · exact FA hN hE m l 147520 888767 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 757695 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 542676 w = true
          · exact FA hN hE m l 542676 235563 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14408 w = true
            · exact FA hN hE m l 14408 1034166 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14668 w = true
            · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 1001398 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 991022 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 24769 w = true
              · exact FA hN hE m l 24769 991022 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 41153 w = true
              · exact FA hN hE m l 41153 991022 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 24785 w = true
              · exact FA hN hE m l 24785 991022 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 24789 w = true
              · exact FA hN hE m l 24789 991018 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 25813 w = true
              · exact FA hN hE m l 25813 989994 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 26325 w = true
              · exact FA hN hE m l 26325 989482 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 986942 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 984894 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 984886 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 325833 w = true
              · exact FA hN hE m l 325833 722742 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 573649 w = true
              · exact FA hN hE m l 573649 211754 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 120 65665 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 98465 w = true
              · exact FB hN hE m l 19290 98465 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 491681 w = true
              · exact FB hN hE m l 19290 491681 a14 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1048478 w = true
            · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1048479 w = true
            · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16885 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14400 w = true
            · exact FA hN hE m l 14400 1034174 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14668 w = true
            · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 47168 w = true
            · exact FA hN hE m l 47168 1001406 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 30921 w = true
              · exact FA hN hE m l 30921 984886 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 63689 w = true
              · exact FA hN hE m l 63689 984886 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 30925 w = true
              · exact FA hN hE m l 30925 984882 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 31949 w = true
              · exact FA hN hE m l 31949 983858 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 32461 w = true
              · exact FA hN hE m l 32461 983346 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 999214 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 325825 w = true
              · exact FA hN hE m l 325825 722750 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 587977 w = true
              · exact FA hN hE m l 587977 460598 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 2160 65665 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 98465 w = true
              · exact FB hN hE m l 20310 98465 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 491681 w = true
              · exact FB hN hE m l 20310 491681 a10 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1044382 w = true
            · exact FB hN hE m l 4192 1044382 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1044383 w = true
            · exact FB hN hE m l 4192 1044383 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 998922 w = true
              · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 12352 w = true
              · exact FA hN hE m l 12352 1036222 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 14668 w = true
              · exact FA hN hE m l 14668 1033906 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14796 w = true
              · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 28736 w = true
              · exact FA hN hE m l 28736 1019838 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 45120 w = true
              · exact FA hN hE m l 45120 1003454 a5 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 30913 w = true
                · exact FA hN hE m l 30913 984894 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 63681 w = true
                · exact FA hN hE m l 63681 984894 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 30921 w = true
                · exact FA hN hE m l 30921 984886 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 30925 w = true
                · exact FA hN hE m l 30925 984882 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 31949 w = true
                · exact FA hN hE m l 31949 983858 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 32461 w = true
                · exact FA hN hE m l 32461 983346 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 225 w = true
                · exact FA hN hE m l 225 1013534 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 49361 w = true
                · exact FA hN hE m l 49361 999214 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 293057 w = true
                · exact FA hN hE m l 293057 722750 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 555209 w = true
                · exact FA hN hE m l 555209 460598 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 65665 w = true
                · exact FB hN hE m l 4192 65665 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 491649 w = true
                · exact FB hN hE m l 32622 491649 a11 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 47565 w = true
          · exact FA hN hE m l 47565 1000498 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 998410 w = true
          · exact FB hN hE m l 33269 998410 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 49101 w = true
          · exact FA hN hE m l 49101 999474 a2 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16448 w = true
            · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 16464 w = true
            · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 16468 w = true
            · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 16470 w = true
            · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 16852 w = true
            · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 16982 w = true
            · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 17492 w = true
            · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 24656 w = true
            · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 30784 w = true
            · exact FA hN hE m l 30784 1017791 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017783 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 32832 w = true
            · exact FA hN hE m l 32832 1003455 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 159808 w = true
            · exact FA hN hE m l 159808 888767 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 290880 w = true
            · exact FA hN hE m l 290880 757695 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 555080 w = true
            · exact FA hN hE m l 555080 493495 a13 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 1048478 w = true
              · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 1048479 w = true
              · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 278095 w = true
        · exact FA hN hE m l 278095 770480 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 998922 w = true
        · exact FB hN hE m l 49653 998922 a1 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 14796 w = true
          · exact FA hN hE m l 14796 1033779 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 15820 w = true
          · exact FA hN hE m l 15820 1032755 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16332 w = true
          · exact FA hN hE m l 16332 1032243 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032125 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032109 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 49264 w = true
          · exact FA hN hE m l 49264 999311 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 147520 w = true
          · exact FA hN hE m l 147520 901053 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 262208 w = true
          · exact FA hN hE m l 262208 786367 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 539080 w = true
          · exact FA hN hE m l 539080 509495 a10 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 14668 w = true
          · exact FA hN hE m l 14668 1033267 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 14796 w = true
          · exact FA hN hE m l 14796 1033779 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 15820 w = true
          · exact FA hN hE m l 15820 1032755 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16332 w = true
          · exact FA hN hE m l 16332 1032243 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032125 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032109 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49264 w = true
          · exact FA hN hE m l 49264 999311 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147520 w = true
          · exact FA hN hE m l 147520 901053 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 262208 w = true
          · exact FA hN hE m l 262208 786367 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 538952 w = true
          · exact FA hN hE m l 538952 509623 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 212992 w = true
          · exact FB hN hE m l 835583 212992 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 221184 w = true
          · exact FB hN hE m l 827391 221184 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 225280 w = true
          · exact FB hN hE m l 823295 225280 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 227328 w = true
          · exact FB hN hE m l 821247 227328 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 1015306 w = true
          · exact FB hN hE m l 33269 1015306 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 1007634 w = true
          · exact FB hN hE m l 40941 1007634 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 746516 w = true
          · exact FB hN hE m l 39915 746516 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 753416 w = true
          · exact FB hN hE m l 33015 753416 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 786312 w = true
          · exact FB hN hE m l 119 786312 a8 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 112 w = true
            · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 116 w = true
            · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 118 w = true
            · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 500 w = true
            · exact FA hN hE m l 500 1048075 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 630 w = true
            · exact FA hN hE m l 630 1047945 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 1140 w = true
            · exact FA hN hE m l 1140 1047435 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 6240 w = true
            · exact FA hN hE m l 6240 1042335 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 6248 w = true
            · exact FA hN hE m l 6248 1042327 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 8288 w = true
            · exact FA hN hE m l 8288 1036191 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 16448 w = true
            · exact FA hN hE m l 16448 1032127 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 32864 w = true
            · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 131190 w = true
            · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 262208 w = true
            · exact FA hN hE m l 262208 786367 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 524404 w = true
            · exact FA hN hE m l 524404 524171 a14 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 212992 w = true
          · exact FB hN hE m l 835583 212992 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 1008658 w = true
          · exact FB hN hE m l 39405 1008658 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 1009170 w = true
          · exact FB hN hE m l 39405 1009170 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 738324 w = true
          · exact FB hN hE m l 39915 738324 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 784776 w = true
          · exact FB hN hE m l 1655 784776 a4 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 112 w = true
            · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 116 w = true
            · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 118 w = true
            · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 500 w = true
            · exact FA hN hE m l 500 1048075 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 630 w = true
            · exact FA hN hE m l 630 1047945 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 1140 w = true
            · exact FA hN hE m l 1140 1047435 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 6240 w = true
            · exact FA hN hE m l 6240 1042335 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 6248 w = true
            · exact FA hN hE m l 6248 1042327 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 8288 w = true
            · exact FA hN hE m l 8288 1036191 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 16448 w = true
            · exact FA hN hE m l 16448 1032127 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 32864 w = true
            · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 131190 w = true
            · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 262208 w = true
            · exact FA hN hE m l 262208 786367 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 524404 w = true
            · exact FA hN hE m l 524404 524171 a14 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 15951 w = true
      · exact FA hN hE m l 15951 1032624 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 998410 w = true
      · exact FB hN hE m l 501 998410 a1 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 14796 w = true
        · exact FA hN hE m l 14796 1033779 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 15820 w = true
        · exact FA hN hE m l 15820 1032755 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 16332 w = true
        · exact FA hN hE m l 16332 1032243 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 96 w = true
        · exact FA hN hE m l 96 1032077 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 118 w = true
        · exact FA hN hE m l 118 1032073 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 16448 w = true
        · exact FA hN hE m l 16448 1032127 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 49264 w = true
        · exact FA hN hE m l 49264 999311 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 147542 w = true
        · exact FA hN hE m l 147542 901033 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 278592 w = true
        · exact FA hN hE m l 278592 753842 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 539080 w = true
        · exact FA hN hE m l 539080 509495 a9 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 14668 w = true
        · exact FA hN hE m l 14668 1033267 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 14796 w = true
        · exact FA hN hE m l 14796 1033779 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 15820 w = true
        · exact FA hN hE m l 15820 1032755 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 16332 w = true
        · exact FA hN hE m l 16332 1032243 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 96 w = true
        · exact FA hN hE m l 96 1032077 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 118 w = true
        · exact FA hN hE m l 118 1032073 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 16448 w = true
        · exact FA hN hE m l 16448 1032127 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 49264 w = true
        · exact FA hN hE m l 49264 999311 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 147542 w = true
        · exact FA hN hE m l 147542 901033 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 278592 w = true
        · exact FA hN hE m l 278592 753842 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 538952 w = true
        · exact FA hN hE m l 538952 509623 a10 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 475136 w = true
        · exact FB hN hE m l 573439 475136 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 483328 w = true
        · exact FB hN hE m l 565247 483328 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 487424 w = true
        · exact FB hN hE m l 561151 487424 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 489472 w = true
        · exact FB hN hE m l 559103 489472 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 1048456 w = true
        · exact FB hN hE m l 119 1048456 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 475152 w = true
        · exact FB hN hE m l 573423 475152 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 475156 w = true
        · exact FB hN hE m l 573419 475156 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 737298 w = true
        · exact FB hN hE m l 311277 737298 a7 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 96 w = true
          · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 112 w = true
          · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 116 w = true
          · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 118 w = true
          · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 500 w = true
          · exact FA hN hE m l 500 1048075 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 630 w = true
          · exact FA hN hE m l 630 1047945 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 1140 w = true
          · exact FA hN hE m l 1140 1047435 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 6240 w = true
          · exact FA hN hE m l 6240 1042335 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 6248 w = true
          · exact FA hN hE m l 6248 1042327 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8288 w = true
          · exact FA hN hE m l 8288 1036191 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 32864 w = true
          · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 131190 w = true
          · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 753842 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 524404 w = true
          · exact FA hN hE m l 524404 524171 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 475136 w = true
        · exact FB hN hE m l 573439 475136 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 1046920 w = true
        · exact FB hN hE m l 1655 1046920 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 1048456 w = true
        · exact FB hN hE m l 119 1048456 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 475152 w = true
        · exact FB hN hE m l 573423 475152 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 475156 w = true
        · exact FB hN hE m l 573419 475156 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 737298 w = true
        · exact FB hN hE m l 311277 737298 a5 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 96 w = true
          · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 112 w = true
          · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 116 w = true
          · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 118 w = true
          · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 500 w = true
          · exact FA hN hE m l 500 1048075 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 630 w = true
          · exact FA hN hE m l 630 1047945 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 1140 w = true
          · exact FA hN hE m l 1140 1047435 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 6240 w = true
          · exact FA hN hE m l 6240 1042335 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 6248 w = true
          · exact FA hN hE m l 6248 1042327 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8288 w = true
          · exact FA hN hE m l 8288 1036191 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 32864 w = true
          · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 131190 w = true
          · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 753842 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 524404 w = true
          · exact FA hN hE m l 524404 524171 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 18 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 458752 w = true
    · exact FB hN hE m l 589823 458752 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 1031976 w = true
    · exact FB hN hE m l 16599 1031976 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 1023912 w = true
    · exact FB hN hE m l 16471 1023912 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 499500 w = true
    · exact FB hN hE m l 540883 499500 a3 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 998410 w = true
      · exact FB hN hE m l 501 998410 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 14539 w = true
      · exact FA hN hE m l 14539 1034036 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 14923 w = true
      · exact FA hN hE m l 14923 1033652 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 14415 w = true
      · exact FA hN hE m l 14415 1034160 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 30923 w = true
      · exact FA hN hE m l 30923 1017652 a4 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 14668 w = true
        · exact FA hN hE m l 14668 1033395 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 14796 w = true
        · exact FA hN hE m l 14796 1033779 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 15692 w = true
        · exact FA hN hE m l 15692 1032883 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 16332 w = true
        · exact FA hN hE m l 16332 1032243 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 96 w = true
        · exact FA hN hE m l 96 1031951 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 118 w = true
        · exact FA hN hE m l 118 1032073 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 16448 w = true
        · exact FA hN hE m l 16448 1032127 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 49264 w = true
        · exact FA hN hE m l 49264 999311 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 147542 w = true
        · exact FA hN hE m l 147542 901033 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 278608 w = true
        · exact FA hN hE m l 278608 769838 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 538952 w = true
        · exact FA hN hE m l 538952 509623 a10 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [6, 15] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 458800 w = true
        · exact FB hN hE m l 589775 458800 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 983088 w = true
        · exact FB hN hE m l 65487 983088 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 475184 w = true
        · exact FB hN hE m l 573391 475184 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 984112 w = true
        · exact FB hN hE m l 64463 984112 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 984624 w = true
        · exact FB hN hE m l 63951 984624 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 983344 w = true
        · exact FB hN hE m l 65231 983344 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 983472 w = true
        · exact FB hN hE m l 65103 983472 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 1001268 w = true
        · exact FB hN hE m l 47307 1001268 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 1000498 w = true
        · exact FB hN hE m l 47565 1000498 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 990250 w = true
        · exact FB hN hE m l 25045 990250 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 998442 w = true
        · exact FB hN hE m l 16853 998442 a10 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 61504 w = true
          · exact FA hN hE m l 61504 987071 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 63552 w = true
          · exact FA hN hE m l 63552 985023 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 47176 w = true
          · exact FA hN hE m l 47176 1001399 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 901033 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 278608 w = true
          · exact FA hN hE m l 278608 769838 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 542548 w = true
          · exact FA hN hE m l 542548 506027 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [1, 18] (hM 17 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 196608 w = true
      · exact FB hN hE m l 851967 196608 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 761640 w = true
      · exact FB hN hE m l 24791 761640 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 761768 w = true
      · exact FB hN hE m l 16471 761768 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 769832 w = true
      · exact FB hN hE m l 16599 769832 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 237356 w = true
      · exact FB hN hE m l 540883 237356 a4 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [6, 15] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 998442 w = true
        · exact FB hN hE m l 49621 998442 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 998954 w = true
        · exact FB hN hE m l 49621 998954 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 474158 w = true
        · exact FB hN hE m l 573905 474158 a2 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49216 w = true
          · exact FA hN hE m l 49216 987071 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 892841 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 757695 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 542676 w = true
          · exact FA hN hE m l 542676 202795 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16853 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14408 w = true
            · exact FA hN hE m l 14408 65591 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 65591 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 65591 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 14412 w = true
            · exact FA hN hE m l 14412 1034034 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 193 w = true
              · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 1040190 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 1036094 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14541 w = true
              · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 15565 w = true
              · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16077 w = true
              · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16577 w = true
              · exact FA hN hE m l 16577 1031998 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 1031982 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 293065 w = true
              · exact FA hN hE m l 293065 755510 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 555209 w = true
              · exact FA hN hE m l 555209 493366 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 120 65665 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 196769 w = true
              · exact FB hN hE m l 19290 196769 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 98433 w = true
              · exact FB hN hE m l 120 98433 a14 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1048478 w = true
            · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1048479 w = true
            · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16885 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14400 w = true
            · exact FA hN hE m l 14400 1034174 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14412 w = true
            · exact FA hN hE m l 14412 1034162 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 63560 w = true
            · exact FA hN hE m l 63560 985015 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 193 w = true
              · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 1040190 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 1036094 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14541 w = true
              · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 15565 w = true
              · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16077 w = true
              · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16577 w = true
              · exact FA hN hE m l 16577 1031998 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 1031982 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 293057 w = true
              · exact FA hN hE m l 293057 755518 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 555209 w = true
              · exact FA hN hE m l 555209 493366 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 2160 65665 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 196769 w = true
              · exact FB hN hE m l 20310 196769 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 98433 w = true
              · exact FB hN hE m l 2160 98433 a14 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1044382 w = true
            · exact FB hN hE m l 4192 1044382 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1044383 w = true
            · exact FB hN hE m l 4192 1044383 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 998922 w = true
              · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 12352 w = true
              · exact FA hN hE m l 12352 1036222 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 14412 w = true
              · exact FA hN hE m l 14412 1034162 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14668 w = true
              · exact FA hN hE m l 14668 1033907 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14796 w = true
              · exact FA hN hE m l 14796 1033779 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 28736 w = true
              · exact FA hN hE m l 28736 1019838 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 63560 w = true
              · exact FA hN hE m l 63560 985015 a6 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 193 w = true
                · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 225 w = true
                · exact FA hN hE m l 225 1048350 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 8385 w = true
                · exact FA hN hE m l 8385 1036094 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 14529 w = true
                · exact FA hN hE m l 14529 1034038 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 14537 w = true
                · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 14541 w = true
                · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15565 w = true
                · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 16077 w = true
                · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 16593 w = true
                · exact FA hN hE m l 16593 1031982 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 32993 w = true
                · exact FA hN hE m l 32993 1015582 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 293057 w = true
                · exact FA hN hE m l 293057 755518 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 817353 w = true
                · exact FA hN hE m l 817353 231222 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 65665 w = true
                · exact FB hN hE m l 4192 65665 a12 (by decide +kernel)
                by_cases a13 : Nat.testBit 196737 w = true
                · exact FB hN hE m l 4192 196737 a13 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 47565 w = true
          · exact FA hN hE m l 47565 1000498 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 998410 w = true
          · exact FB hN hE m l 33269 998410 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 49101 w = true
          · exact FA hN hE m l 49101 999474 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 63949 w = true
          · exact FA hN hE m l 63949 984114 a3 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49216 w = true
          · exact FA hN hE m l 49216 987071 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 892841 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 757695 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 542676 w = true
          · exact FA hN hE m l 542676 235563 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16853 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 1001398 a3 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 193 w = true
              · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 1040190 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 1036094 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14541 w = true
              · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 15565 w = true
              · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16077 w = true
              · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16577 w = true
              · exact FA hN hE m l 16577 1031998 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 1031982 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 293065 w = true
              · exact FA hN hE m l 293065 755510 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 803025 w = true
              · exact FA hN hE m l 803025 244522 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 120 65665 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 196769 w = true
              · exact FB hN hE m l 19290 196769 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 98433 w = true
              · exact FB hN hE m l 120 98433 a14 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1048478 w = true
            · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1048479 w = true
            · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16885 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14400 w = true
            · exact FA hN hE m l 14400 1034174 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14412 w = true
            · exact FA hN hE m l 14412 1034162 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 47168 w = true
            · exact FA hN hE m l 47168 1001406 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 193 w = true
              · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 1040190 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 1036094 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14541 w = true
              · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 15565 w = true
              · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16077 w = true
              · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16577 w = true
              · exact FA hN hE m l 16577 1031998 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 1031982 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 293057 w = true
              · exact FA hN hE m l 293057 755518 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 817353 w = true
              · exact FA hN hE m l 817353 231222 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 2160 65665 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 196769 w = true
              · exact FB hN hE m l 20310 196769 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 98433 w = true
              · exact FB hN hE m l 2160 98433 a14 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1044382 w = true
            · exact FB hN hE m l 4192 1044382 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1044383 w = true
            · exact FB hN hE m l 4192 1044383 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 998922 w = true
              · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 12352 w = true
              · exact FA hN hE m l 12352 1036222 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 14412 w = true
              · exact FA hN hE m l 14412 1034162 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14668 w = true
              · exact FA hN hE m l 14668 1033907 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14796 w = true
              · exact FA hN hE m l 14796 1033779 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 28736 w = true
              · exact FA hN hE m l 28736 1019838 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 45120 w = true
              · exact FA hN hE m l 45120 1003454 a6 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 193 w = true
                · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 225 w = true
                · exact FA hN hE m l 225 1048350 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 8385 w = true
                · exact FA hN hE m l 8385 1036094 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 14529 w = true
                · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 14537 w = true
                · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 14541 w = true
                · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15565 w = true
                · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 16077 w = true
                · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 16593 w = true
                · exact FA hN hE m l 16593 1031982 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 32993 w = true
                · exact FA hN hE m l 32993 1015582 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 293057 w = true
                · exact FA hN hE m l 293057 755518 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 817353 w = true
                · exact FA hN hE m l 817353 231222 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 65665 w = true
                · exact FB hN hE m l 4192 65665 a12 (by decide +kernel)
                by_cases a13 : Nat.testBit 196737 w = true
                · exact FB hN hE m l 4192 196737 a13 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49216 w = true
          · exact FA hN hE m l 49216 987071 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147542 w = true
          · exact FA hN hE m l 147542 892841 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 757695 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 542676 w = true
          · exact FA hN hE m l 542676 235563 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16853 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 1001398 a3 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 193 w = true
              · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 1040190 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 1036094 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14541 w = true
              · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 15565 w = true
              · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16077 w = true
              · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16577 w = true
              · exact FA hN hE m l 16577 1031998 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 1031982 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 49361 w = true
              · exact FA hN hE m l 49361 999214 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 293065 w = true
              · exact FA hN hE m l 293065 755510 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 803025 w = true
              · exact FA hN hE m l 803025 244522 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 120 65665 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 229537 w = true
              · exact FB hN hE m l 19290 229537 a14 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1048478 w = true
            · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1048479 w = true
            · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16885 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14400 w = true
            · exact FA hN hE m l 14400 1034174 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14412 w = true
            · exact FA hN hE m l 14412 1034162 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 47168 w = true
            · exact FA hN hE m l 47168 1001406 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 193 w = true
              · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 1040190 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 1036094 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14541 w = true
              · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 15565 w = true
              · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16077 w = true
              · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16577 w = true
              · exact FA hN hE m l 16577 1031998 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 1031982 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 49361 w = true
              · exact FA hN hE m l 49361 999214 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 293057 w = true
              · exact FA hN hE m l 293057 755518 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 817353 w = true
              · exact FA hN hE m l 817353 231222 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 2160 65665 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 229537 w = true
              · exact FB hN hE m l 20310 229537 a14 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1044382 w = true
            · exact FB hN hE m l 4192 1044382 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1044383 w = true
            · exact FB hN hE m l 4192 1044383 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 998922 w = true
              · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 12352 w = true
              · exact FA hN hE m l 12352 1036222 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 14412 w = true
              · exact FA hN hE m l 14412 1034162 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14668 w = true
              · exact FA hN hE m l 14668 1033907 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14796 w = true
              · exact FA hN hE m l 14796 1033779 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 28736 w = true
              · exact FA hN hE m l 28736 1019838 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 45120 w = true
              · exact FA hN hE m l 45120 1003454 a6 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 193 w = true
                · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 225 w = true
                · exact FA hN hE m l 225 1048350 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 8385 w = true
                · exact FA hN hE m l 8385 1036094 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 14529 w = true
                · exact FA hN hE m l 14529 1034038 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 14537 w = true
                · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 14541 w = true
                · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15565 w = true
                · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 16077 w = true
                · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 16593 w = true
                · exact FA hN hE m l 16593 1031982 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 32961 w = true
                · exact FA hN hE m l 32961 1015614 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 293057 w = true
                · exact FA hN hE m l 293057 755518 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 817353 w = true
                · exact FA hN hE m l 817353 231222 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 65665 w = true
                · exact FB hN hE m l 4192 65665 a12 (by decide +kernel)
                by_cases a13 : Nat.testBit 196737 w = true
                · exact FB hN hE m l 4192 196737 a13 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 47565 w = true
          · exact FA hN hE m l 47565 1000498 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 998410 w = true
          · exact FB hN hE m l 33269 998410 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 49101 w = true
          · exact FA hN hE m l 49101 999474 a2 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16448 w = true
            · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 16464 w = true
            · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 16468 w = true
            · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 16470 w = true
            · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 16852 w = true
            · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 16982 w = true
            · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 17492 w = true
            · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 24656 w = true
            · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 30784 w = true
            · exact FA hN hE m l 30784 1017791 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017783 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 32832 w = true
            · exact FA hN hE m l 32832 1003455 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 161870 w = true
            · exact FA hN hE m l 161870 886705 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 290880 w = true
            · exact FA hN hE m l 290880 757695 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 555080 w = true
            · exact FA hN hE m l 555080 493495 a13 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 1048478 w = true
              · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 1048479 w = true
              · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 998922 w = true
        · exact FB hN hE m l 49653 998922 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 30923 w = true
        · exact FA hN hE m l 30923 755508 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 30927 w = true
        · exact FA hN hE m l 30927 755504 a2 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 14668 w = true
          · exact FA hN hE m l 14668 1033395 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 14796 w = true
          · exact FA hN hE m l 14796 1033779 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 15692 w = true
          · exact FA hN hE m l 15692 1032883 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16332 w = true
          · exact FA hN hE m l 16332 1032243 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032125 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032109 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49264 w = true
          · exact FA hN hE m l 49264 999311 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147536 w = true
          · exact FA hN hE m l 147536 901037 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 262208 w = true
          · exact FA hN hE m l 262208 786367 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 538952 w = true
          · exact FA hN hE m l 538952 509623 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [6, 15] (hM 5 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 196656 w = true
          · exact FB hN hE m l 851919 196656 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 720944 w = true
          · exact FB hN hE m l 327631 720944 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 213040 w = true
          · exact FB hN hE m l 835535 213040 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 721968 w = true
          · exact FB hN hE m l 326607 721968 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 722480 w = true
          · exact FB hN hE m l 326095 722480 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 721200 w = true
          · exact FB hN hE m l 327375 721200 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 721328 w = true
          · exact FB hN hE m l 327247 721328 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 1000498 w = true
          · exact FB hN hE m l 47565 1000498 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 998442 w = true
          · exact FB hN hE m l 49621 998442 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 196660 w = true
          · exact FB hN hE m l 851915 196660 a9 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16448 w = true
            · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 16464 w = true
            · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 16468 w = true
            · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 16470 w = true
            · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 16852 w = true
            · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 16982 w = true
            · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 17492 w = true
            · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 24656 w = true
            · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 16496 w = true
            · exact FA hN hE m l 16496 1032079 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 61504 w = true
            · exact FA hN hE m l 61504 987071 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 63552 w = true
            · exact FA hN hE m l 63552 985023 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 1001399 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 147536 w = true
            · exact FA hN hE m l 147536 901037 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 262208 w = true
            · exact FA hN hE m l 262208 786367 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 542548 w = true
            · exact FA hN hE m l 542548 506027 a14 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [6, 15] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 998442 w = true
        · exact FB hN hE m l 49621 998442 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 998954 w = true
        · exact FB hN hE m l 49621 998954 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 474158 w = true
        · exact FB hN hE m l 573905 474158 a2 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49216 w = true
          · exact FA hN hE m l 49216 987071 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147520 w = true
          · exact FA hN hE m l 147520 888767 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 757695 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 542676 w = true
          · exact FA hN hE m l 542676 202795 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16853 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14408 w = true
            · exact FA hN hE m l 14408 65591 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 65591 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 65591 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 14412 w = true
            · exact FA hN hE m l 14412 1034034 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 193 w = true
              · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 1040190 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 1036094 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14541 w = true
              · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 15565 w = true
              · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16077 w = true
              · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16577 w = true
              · exact FA hN hE m l 16577 1031998 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 1031982 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 293065 w = true
              · exact FA hN hE m l 293065 755510 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 555209 w = true
              · exact FA hN hE m l 555209 493366 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 120 65665 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 98465 w = true
              · exact FB hN hE m l 19290 98465 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 491681 w = true
              · exact FB hN hE m l 19290 491681 a14 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1048478 w = true
            · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1048479 w = true
            · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16885 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14400 w = true
            · exact FA hN hE m l 14400 1034174 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14412 w = true
            · exact FA hN hE m l 14412 1034162 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 63560 w = true
            · exact FA hN hE m l 63560 985015 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 193 w = true
              · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 1040190 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 1036094 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14541 w = true
              · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 15565 w = true
              · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16077 w = true
              · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16577 w = true
              · exact FA hN hE m l 16577 1031998 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 1031982 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 293057 w = true
              · exact FA hN hE m l 293057 755518 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 555209 w = true
              · exact FA hN hE m l 555209 493366 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 2160 65665 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 98465 w = true
              · exact FB hN hE m l 20310 98465 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 491681 w = true
              · exact FB hN hE m l 20310 491681 a14 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1044382 w = true
            · exact FB hN hE m l 4192 1044382 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1044383 w = true
            · exact FB hN hE m l 4192 1044383 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 998922 w = true
              · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 12352 w = true
              · exact FA hN hE m l 12352 1036222 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 14412 w = true
              · exact FA hN hE m l 14412 1034162 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14668 w = true
              · exact FA hN hE m l 14668 1033907 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14796 w = true
              · exact FA hN hE m l 14796 1033779 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 28736 w = true
              · exact FA hN hE m l 28736 1019838 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 63560 w = true
              · exact FA hN hE m l 63560 985015 a6 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 193 w = true
                · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 225 w = true
                · exact FA hN hE m l 225 1048350 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 8385 w = true
                · exact FA hN hE m l 8385 1036094 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 14529 w = true
                · exact FA hN hE m l 14529 1034038 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 14537 w = true
                · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 14541 w = true
                · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15565 w = true
                · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 16077 w = true
                · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 16593 w = true
                · exact FA hN hE m l 16593 1031982 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 32993 w = true
                · exact FA hN hE m l 32993 1015582 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 293057 w = true
                · exact FA hN hE m l 293057 755518 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 555209 w = true
                · exact FA hN hE m l 555209 493366 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 65665 w = true
                · exact FB hN hE m l 4192 65665 a12 (by decide +kernel)
                by_cases a13 : Nat.testBit 491649 w = true
                · exact FB hN hE m l 32622 491649 a13 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 47565 w = true
          · exact FA hN hE m l 47565 1000498 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 998410 w = true
          · exact FB hN hE m l 33269 998410 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 49101 w = true
          · exact FA hN hE m l 49101 999474 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 63949 w = true
          · exact FA hN hE m l 63949 984114 a3 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49216 w = true
          · exact FA hN hE m l 49216 987071 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147520 w = true
          · exact FA hN hE m l 147520 888767 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 757695 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 542676 w = true
          · exact FA hN hE m l 542676 235563 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16853 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 1001398 a3 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 193 w = true
              · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 1040190 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 1036094 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14541 w = true
              · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 15565 w = true
              · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16077 w = true
              · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16577 w = true
              · exact FA hN hE m l 16577 1031998 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 1031982 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 293065 w = true
              · exact FA hN hE m l 293065 755510 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 540881 w = true
              · exact FA hN hE m l 540881 244522 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 120 65665 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 98465 w = true
              · exact FB hN hE m l 19290 98465 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 491681 w = true
              · exact FB hN hE m l 19290 491681 a14 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1048478 w = true
            · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1048479 w = true
            · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16885 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14400 w = true
            · exact FA hN hE m l 14400 1034174 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14412 w = true
            · exact FA hN hE m l 14412 1034162 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 47168 w = true
            · exact FA hN hE m l 47168 1001406 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 193 w = true
              · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 1040190 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 1036094 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14541 w = true
              · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 15565 w = true
              · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16077 w = true
              · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16577 w = true
              · exact FA hN hE m l 16577 1031998 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 1031982 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 293057 w = true
              · exact FA hN hE m l 293057 755518 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 555209 w = true
              · exact FA hN hE m l 555209 493366 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 2160 65665 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 98465 w = true
              · exact FB hN hE m l 20310 98465 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 491681 w = true
              · exact FB hN hE m l 20310 491681 a14 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1044382 w = true
            · exact FB hN hE m l 4192 1044382 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1044383 w = true
            · exact FB hN hE m l 4192 1044383 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 998922 w = true
              · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 12352 w = true
              · exact FA hN hE m l 12352 1036222 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 14412 w = true
              · exact FA hN hE m l 14412 1034162 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14668 w = true
              · exact FA hN hE m l 14668 1033907 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14796 w = true
              · exact FA hN hE m l 14796 1033779 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 28736 w = true
              · exact FA hN hE m l 28736 1019838 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 45120 w = true
              · exact FA hN hE m l 45120 1003454 a6 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 193 w = true
                · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 225 w = true
                · exact FA hN hE m l 225 1048350 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 8385 w = true
                · exact FA hN hE m l 8385 1036094 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 14529 w = true
                · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 14537 w = true
                · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 14541 w = true
                · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15565 w = true
                · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 16077 w = true
                · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 16593 w = true
                · exact FA hN hE m l 16593 1031982 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 32993 w = true
                · exact FA hN hE m l 32993 1015582 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 293057 w = true
                · exact FA hN hE m l 293057 755518 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 555209 w = true
                · exact FA hN hE m l 555209 493366 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 65665 w = true
                · exact FB hN hE m l 4192 65665 a12 (by decide +kernel)
                by_cases a13 : Nat.testBit 491649 w = true
                · exact FB hN hE m l 32622 491649 a13 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 16468 w = true
          · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16982 w = true
          · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 17492 w = true
          · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 24656 w = true
          · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49216 w = true
          · exact FA hN hE m l 49216 987071 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147520 w = true
          · exact FA hN hE m l 147520 888767 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 757695 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 542676 w = true
          · exact FA hN hE m l 542676 235563 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16853 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 47176 w = true
            · exact FA hN hE m l 47176 1001398 a3 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 193 w = true
              · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 1040190 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 1036094 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14541 w = true
              · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 15565 w = true
              · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16077 w = true
              · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16577 w = true
              · exact FA hN hE m l 16577 1031998 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 1031982 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 49361 w = true
              · exact FA hN hE m l 49361 999214 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 293065 w = true
              · exact FA hN hE m l 293065 755510 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 540881 w = true
              · exact FA hN hE m l 540881 244522 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 120 65665 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 98465 w = true
              · exact FB hN hE m l 19290 98465 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 491681 w = true
              · exact FB hN hE m l 19290 491681 a15 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1048478 w = true
            · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1048479 w = true
            · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 998922 w = true
            · exact FB hN hE m l 16885 998922 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 14400 w = true
            · exact FA hN hE m l 14400 1034174 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 14412 w = true
            · exact FA hN hE m l 14412 1034162 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 14796 w = true
            · exact FA hN hE m l 14796 1033779 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017782 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 47168 w = true
            · exact FA hN hE m l 47168 1001406 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 193 w = true
              · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 8385 w = true
              · exact FA hN hE m l 8385 1040190 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 12481 w = true
              · exact FA hN hE m l 12481 1036094 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14529 w = true
              · exact FA hN hE m l 14529 1034046 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14537 w = true
              · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 14541 w = true
              · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 15565 w = true
              · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16077 w = true
              · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16577 w = true
              · exact FA hN hE m l 16577 1031998 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16593 w = true
              · exact FA hN hE m l 16593 1031982 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 49361 w = true
              · exact FA hN hE m l 49361 999214 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 293057 w = true
              · exact FA hN hE m l 293057 755518 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 555209 w = true
              · exact FA hN hE m l 555209 493366 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 65665 w = true
              · exact FB hN hE m l 2160 65665 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 98465 w = true
              · exact FB hN hE m l 20310 98465 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 491681 w = true
              · exact FB hN hE m l 20310 491681 a15 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1044382 w = true
            · exact FB hN hE m l 4192 1044382 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 1044383 w = true
            · exact FB hN hE m l 4192 1044383 a1 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 998922 w = true
              · exact FB hN hE m l 501 998922 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 12352 w = true
              · exact FA hN hE m l 12352 1036222 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 14412 w = true
              · exact FA hN hE m l 14412 1034162 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 14668 w = true
              · exact FA hN hE m l 14668 1033907 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 14796 w = true
              · exact FA hN hE m l 14796 1033779 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 28736 w = true
              · exact FA hN hE m l 28736 1019838 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 45120 w = true
              · exact FA hN hE m l 45120 1003454 a6 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 8] (hM 7 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 193 w = true
                · exact FA hN hE m l 193 1048382 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 225 w = true
                · exact FA hN hE m l 225 1048350 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 8385 w = true
                · exact FA hN hE m l 8385 1036094 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 14529 w = true
                · exact FA hN hE m l 14529 1034038 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 14537 w = true
                · exact FA hN hE m l 14537 1034038 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 14541 w = true
                · exact FA hN hE m l 14541 1034034 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15565 w = true
                · exact FA hN hE m l 15565 1033010 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 16077 w = true
                · exact FA hN hE m l 16077 1032498 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 16593 w = true
                · exact FA hN hE m l 16593 1031982 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 32961 w = true
                · exact FA hN hE m l 32961 1015614 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 293057 w = true
                · exact FA hN hE m l 293057 755518 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 555209 w = true
                · exact FA hN hE m l 555209 493366 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 65665 w = true
                · exact FB hN hE m l 4192 65665 a12 (by decide +kernel)
                by_cases a13 : Nat.testBit 491649 w = true
                · exact FB hN hE m l 32622 491649 a13 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 47565 w = true
          · exact FA hN hE m l 47565 1000498 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 998410 w = true
          · exact FB hN hE m l 33269 998410 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 49101 w = true
          · exact FA hN hE m l 49101 999474 a2 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16448 w = true
            · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 16464 w = true
            · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 16468 w = true
            · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 16470 w = true
            · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 16852 w = true
            · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 16982 w = true
            · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 17492 w = true
            · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 24656 w = true
            · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 30784 w = true
            · exact FA hN hE m l 30784 1017791 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 30792 w = true
            · exact FA hN hE m l 30792 1017783 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 32832 w = true
            · exact FA hN hE m l 32832 1003455 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 159808 w = true
            · exact FA hN hE m l 159808 888767 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 290880 w = true
            · exact FA hN hE m l 290880 757695 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 555080 w = true
            · exact FA hN hE m l 555080 493495 a13 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 1048478 w = true
              · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 1048479 w = true
              · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 278223 w = true
        · exact FA hN hE m l 278223 770352 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 998922 w = true
        · exact FB hN hE m l 49653 998922 a1 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 14668 w = true
          · exact FA hN hE m l 14668 1033395 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 14796 w = true
          · exact FA hN hE m l 14796 1033779 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 15692 w = true
          · exact FA hN hE m l 15692 1032883 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16332 w = true
          · exact FA hN hE m l 16332 1032243 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032125 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16464 w = true
          · exact FA hN hE m l 16464 1032109 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 16470 w = true
          · exact FA hN hE m l 16470 1032105 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 16496 w = true
          · exact FA hN hE m l 16496 1032079 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 49264 w = true
          · exact FA hN hE m l 49264 999311 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 147520 w = true
          · exact FA hN hE m l 147520 901053 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 262208 w = true
          · exact FA hN hE m l 262208 786367 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 538952 w = true
          · exact FA hN hE m l 538952 509623 a11 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 212992 w = true
          · exact FB hN hE m l 835583 212992 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 221184 w = true
          · exact FB hN hE m l 827391 221184 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 225280 w = true
          · exact FB hN hE m l 823295 225280 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 227328 w = true
          · exact FB hN hE m l 821247 227328 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 1015306 w = true
          · exact FB hN hE m l 33269 1015306 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 1007634 w = true
          · exact FB hN hE m l 40941 1007634 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 746516 w = true
          · exact FB hN hE m l 39915 746516 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 753544 w = true
          · exact FB hN hE m l 32887 753544 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 786312 w = true
          · exact FB hN hE m l 119 786312 a8 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 112 w = true
            · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 116 w = true
            · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 118 w = true
            · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 500 w = true
            · exact FA hN hE m l 500 1048075 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 630 w = true
            · exact FA hN hE m l 630 1047945 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 1140 w = true
            · exact FA hN hE m l 1140 1047435 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 6240 w = true
            · exact FA hN hE m l 6240 1042335 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 6248 w = true
            · exact FA hN hE m l 6248 1042327 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 8288 w = true
            · exact FA hN hE m l 8288 1036191 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 16448 w = true
            · exact FA hN hE m l 16448 1032127 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 32864 w = true
            · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 131190 w = true
            · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 262208 w = true
            · exact FA hN hE m l 262208 786367 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 524404 w = true
            · exact FA hN hE m l 524404 524171 a14 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 212992 w = true
          · exact FB hN hE m l 835583 212992 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 1008658 w = true
          · exact FB hN hE m l 39405 1008658 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 1009170 w = true
          · exact FB hN hE m l 39405 1009170 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 738324 w = true
          · exact FB hN hE m l 39915 738324 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 746768 w = true
          · exact FB hN hE m l 39659 746768 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 785672 w = true
          · exact FB hN hE m l 759 785672 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 786312 w = true
          · exact FB hN hE m l 262263 786312 a6 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 112 w = true
            · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 116 w = true
            · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 118 w = true
            · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 500 w = true
            · exact FA hN hE m l 500 1048075 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 630 w = true
            · exact FA hN hE m l 630 1047945 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 1140 w = true
            · exact FA hN hE m l 1140 1047435 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 6240 w = true
            · exact FA hN hE m l 6240 1042335 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 6248 w = true
            · exact FA hN hE m l 6248 1042327 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 8288 w = true
            · exact FA hN hE m l 8288 1036191 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 16448 w = true
            · exact FA hN hE m l 16448 1032127 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 32864 w = true
            · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 131190 w = true
            · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 262208 w = true
            · exact FA hN hE m l 262208 786367 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 524404 w = true
            · exact FA hN hE m l 524404 524171 a14 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 16079 w = true
      · exact FA hN hE m l 16079 1032496 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 998410 w = true
      · exact FB hN hE m l 501 998410 a1 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 14668 w = true
        · exact FA hN hE m l 14668 1033395 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 14796 w = true
        · exact FA hN hE m l 14796 1033779 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 15692 w = true
        · exact FA hN hE m l 15692 1032883 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 16332 w = true
        · exact FA hN hE m l 16332 1032243 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 96 w = true
        · exact FA hN hE m l 96 1032077 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 118 w = true
        · exact FA hN hE m l 118 1032073 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 16448 w = true
        · exact FA hN hE m l 16448 1032127 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 49264 w = true
        · exact FA hN hE m l 49264 999311 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 147542 w = true
        · exact FA hN hE m l 147542 901033 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 278592 w = true
        · exact FA hN hE m l 278592 753970 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 538952 w = true
        · exact FA hN hE m l 538952 509623 a10 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 475136 w = true
        · exact FB hN hE m l 573439 475136 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 483328 w = true
        · exact FB hN hE m l 565247 483328 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 487424 w = true
        · exact FB hN hE m l 561151 487424 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 489472 w = true
        · exact FB hN hE m l 559103 489472 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 1048456 w = true
        · exact FB hN hE m l 119 1048456 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 475152 w = true
        · exact FB hN hE m l 573423 475152 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 475156 w = true
        · exact FB hN hE m l 573419 475156 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 737298 w = true
        · exact FB hN hE m l 311277 737298 a7 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 96 w = true
          · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 112 w = true
          · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 116 w = true
          · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 118 w = true
          · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 500 w = true
          · exact FA hN hE m l 500 1048075 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 630 w = true
          · exact FA hN hE m l 630 1047945 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 1140 w = true
          · exact FA hN hE m l 1140 1047435 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 6240 w = true
          · exact FA hN hE m l 6240 1042335 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 6248 w = true
          · exact FA hN hE m l 6248 1042327 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8288 w = true
          · exact FA hN hE m l 8288 1036191 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 32864 w = true
          · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 131190 w = true
          · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 753970 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 524404 w = true
          · exact FA hN hE m l 524404 524171 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 475136 w = true
        · exact FB hN hE m l 573439 475136 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 1048456 w = true
        · exact FB hN hE m l 119 1048456 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 475152 w = true
        · exact FB hN hE m l 573423 475152 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 475156 w = true
        · exact FB hN hE m l 573419 475156 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 737298 w = true
        · exact FB hN hE m l 311277 737298 a4 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 96 w = true
          · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 112 w = true
          · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 116 w = true
          · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 118 w = true
          · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 500 w = true
          · exact FA hN hE m l 500 1048075 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 630 w = true
          · exact FA hN hE m l 630 1047945 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 1140 w = true
          · exact FA hN hE m l 1140 1047435 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 6240 w = true
          · exact FA hN hE m l 6240 1042335 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 6248 w = true
          · exact FA hN hE m l 6248 1042327 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8288 w = true
          · exact FA hN hE m l 8288 1036191 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 32864 w = true
          · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 131190 w = true
          · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 278592 w = true
          · exact FA hN hE m l 278592 753970 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 524404 w = true
          · exact FA hN hE m l 524404 524171 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 13 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 998410 w = true
    · exact FB hN hE m l 501 998410 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 14797 w = true
    · exact FA hN hE m l 14797 1033266 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 16333 w = true
    · exact FA hN hE m l 16333 1032242 a2 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 16448 w = true
      · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 16464 w = true
      · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 16468 w = true
      · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 16470 w = true
      · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 16852 w = true
      · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 16982 w = true
      · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 17492 w = true
      · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 24656 w = true
      · exact FA hN hE m l 24656 1023919 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 30784 w = true
      · exact FA hN hE m l 30784 1017791 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 30792 w = true
      · exact FA hN hE m l 30792 1017783 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 161866 w = true
      · exact FA hN hE m l 161866 886709 a10 (by decide +kernel)
      by_cases a11 : Nat.testBit 292938 w = true
      · exact FA hN hE m l 292938 624565 a11 (by decide +kernel)
      by_cases a12 : Nat.testBit 555080 w = true
      · exact FA hN hE m l 555080 493495 a12 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 1048478 w = true
        · exact FB hN hE m l 96 1048478 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 1048479 w = true
        · exact FB hN hE m l 96 1048479 a1 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [6, 15] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 1015358 w = true
        · exact FB hN hE m l 32832 1015358 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 1015614 w = true
        · exact FB hN hE m l 32832 1015614 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 1015742 w = true
        · exact FB hN hE m l 32832 1015742 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 1015743 w = true
        · exact FB hN hE m l 32832 1015743 a3 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [5, 13] (hM 12 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 990218 w = true
      · exact FB hN hE m l 501 990218 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 6605 w = true
      · exact FA hN hE m l 6605 1041458 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 8141 w = true
      · exact FA hN hE m l 8141 1040434 a2 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 1048074 w = true
        · exact FB hN hE m l 501 1048074 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 1040402 w = true
        · exact FB hN hE m l 8173 1040402 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 523278 w = true
        · exact FB hN hE m l 524785 523278 a2 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 96 w = true
          · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 112 w = true
          · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 116 w = true
          · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 118 w = true
          · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 500 w = true
          · exact FA hN hE m l 500 1048075 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 630 w = true
          · exact FA hN hE m l 630 1047945 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 1140 w = true
          · exact FA hN hE m l 1140 1047435 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 6240 w = true
          · exact FA hN hE m l 6240 1042335 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 6248 w = true
          · exact FA hN hE m l 6248 1042327 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8288 w = true
          · exact FA hN hE m l 8288 1040287 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 32864 w = true
          · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 131190 w = true
          · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 278614 w = true
          · exact FA hN hE m l 278614 630697 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 524400 w = true
          · exact FA hN hE m l 524400 524175 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 96 w = true
          · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 112 w = true
          · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 116 w = true
          · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 118 w = true
          · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 372 w = true
          · exact FA hN hE m l 372 1048202 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 630 w = true
          · exact FA hN hE m l 630 1047945 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 1908 w = true
          · exact FA hN hE m l 1908 1046666 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 6240 w = true
          · exact FA hN hE m l 6240 1042334 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8044 w = true
          · exact FA hN hE m l 8044 1040530 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8288 w = true
          · exact FA hN hE m l 8288 1040031 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 32864 w = true
          · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 131190 w = true
          · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 278614 w = true
          · exact FA hN hE m l 278614 630697 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 524400 w = true
          · exact FA hN hE m l 524400 524175 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 96 w = true
          · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 112 w = true
          · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 116 w = true
          · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 118 w = true
          · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 630 w = true
          · exact FA hN hE m l 630 1047945 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 1652 w = true
          · exact FA hN hE m l 1652 1046794 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 6240 w = true
          · exact FA hN hE m l 6240 1042202 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 7788 w = true
          · exact FA hN hE m l 7788 1040658 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 15980 w = true
          · exact FA hN hE m l 15980 1032466 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 2036 w = true
          · exact FA hN hE m l 2036 1030155 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 32864 w = true
          · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 131190 w = true
          · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 278614 w = true
          · exact FA hN hE m l 278614 630697 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 524400 w = true
          · exact FA hN hE m l 524400 524175 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 16448 w = true
        · exact FA hN hE m l 16448 1032127 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 16464 w = true
        · exact FA hN hE m l 16464 1032111 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 16468 w = true
        · exact FA hN hE m l 16468 1032107 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 16470 w = true
        · exact FA hN hE m l 16470 1032105 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 16852 w = true
        · exact FA hN hE m l 16852 1031723 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 16982 w = true
        · exact FA hN hE m l 16982 1031593 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 17492 w = true
        · exact FA hN hE m l 17492 1031083 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 22592 w = true
        · exact FA hN hE m l 22592 1025983 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 22600 w = true
        · exact FA hN hE m l 22600 1025975 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 24656 w = true
        · exact FA hN hE m l 24656 1023919 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 16496 w = true
        · exact FA hN hE m l 16496 1032079 a10 (by decide +kernel)
        by_cases a11 : Nat.testBit 153674 w = true
        · exact FA hN hE m l 153674 886709 a11 (by decide +kernel)
        by_cases a12 : Nat.testBit 415818 w = true
        · exact FA hN hE m l 415818 624565 a12 (by decide +kernel)
        by_cases a13 : Nat.testBit 548680 w = true
        · exact FA hN hE m l 548680 491703 a13 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [6, 15] (hM 5 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 1015358 w = true
          · exact FB hN hE m l 32832 1015358 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 1015614 w = true
          · exact FB hN hE m l 32832 1015614 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 1015742 w = true
          · exact FB hN hE m l 32832 1015742 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 1015743 w = true
          · exact FB hN hE m l 32832 1015743 a3 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 14 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 1048074 w = true
        · exact FB hN hE m l 501 1048074 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 1040402 w = true
        · exact FB hN hE m l 8173 1040402 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 523278 w = true
        · exact FB hN hE m l 524785 523278 a2 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 96 w = true
          · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 112 w = true
          · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 116 w = true
          · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 118 w = true
          · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 500 w = true
          · exact FA hN hE m l 500 1048075 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 630 w = true
          · exact FA hN hE m l 630 1047945 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 1140 w = true
          · exact FA hN hE m l 1140 1047435 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 6240 w = true
          · exact FA hN hE m l 6240 1042335 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 6248 w = true
          · exact FA hN hE m l 6248 1042327 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8288 w = true
          · exact FA hN hE m l 8288 1040287 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 32864 w = true
          · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 131190 w = true
          · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 278614 w = true
          · exact FA hN hE m l 278614 630697 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 524400 w = true
          · exact FA hN hE m l 524400 524175 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 96 w = true
          · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 112 w = true
          · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 116 w = true
          · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 118 w = true
          · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 372 w = true
          · exact FA hN hE m l 372 1048202 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 630 w = true
          · exact FA hN hE m l 630 1047945 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 1908 w = true
          · exact FA hN hE m l 1908 1046666 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 6240 w = true
          · exact FA hN hE m l 6240 1042334 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8044 w = true
          · exact FA hN hE m l 8044 1040530 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8288 w = true
          · exact FA hN hE m l 8288 1040031 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 16852 w = true
          · exact FA hN hE m l 16852 1031723 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 32864 w = true
          · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 131190 w = true
          · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 278614 w = true
          · exact FA hN hE m l 278614 630697 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 524400 w = true
          · exact FA hN hE m l 524400 524175 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 16] (hM 6 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 96 w = true
          · exact FA hN hE m l 96 1048479 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 112 w = true
          · exact FA hN hE m l 112 1048463 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 116 w = true
          · exact FA hN hE m l 116 1048459 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 118 w = true
          · exact FA hN hE m l 118 1048457 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 630 w = true
          · exact FA hN hE m l 630 1047945 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 1652 w = true
          · exact FA hN hE m l 1652 1046794 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 6240 w = true
          · exact FA hN hE m l 6240 1042202 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 7788 w = true
          · exact FA hN hE m l 7788 1040658 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 15980 w = true
          · exact FA hN hE m l 15980 1032466 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 2036 w = true
          · exact FA hN hE m l 2036 1030155 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 16448 w = true
          · exact FA hN hE m l 16448 1032127 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 32864 w = true
          · exact FA hN hE m l 32864 1015711 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 131190 w = true
          · exact FA hN hE m l 131190 917385 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 278614 w = true
          · exact FA hN hE m l 278614 630697 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 524400 w = true
          · exact FA hN hE m l 524400 524175 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
