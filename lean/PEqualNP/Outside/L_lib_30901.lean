import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30901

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

end PEqualNP.Outside.L_lib_30901

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open PEqualNP.Outside.L_lib_30901 in
theorem PEqualNP.Outside.L_lib_30901 : (let N : List (List ℕ) := [[1, 5], [2, 7], [3, 4], [4, 13], [0, 17], [1, 6], [1, 2], [2, 8], [3, 9], [2, 10], [3, 11], [2, 12], [2, 3], [4, 14, 23], [0, 15], [4, 16], [0, 4], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [0, 1], [0, 15]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 24 → ∀ w ∈ ([[1, 5], [2, 7], [3, 4], [4, 13], [0, 17], [1, 6], [1, 2], [2, 8], [3, 9], [2, 10], [3, 11], [2, 12], [2, 3], [4, 14, 23], [0, 15], [4, 16], [0, 4], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [0, 1], [0, 15]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, m, k, l, e⟩ := X [1, 2] (hM 6 (by norm_num)) (by decide)
  by_cases a0 : Nat.testBit 26601 w = true
  · exact FA hN hE m l 26601 16748566 a0 (by decide +kernel)
  by_cases a1 : Nat.testBit 16253025 w = true
  · exact FB hN hE m l 394910 16253025 a1 (by decide +kernel)
  by_cases a2 : Nat.testBit 32233 w = true
  · exact FA hN hE m l 32233 16744982 a2 (by decide +kernel)
  by_cases a3 : Nat.testBit 16351329 w = true
  · exact FB hN hE m l 394910 16351329 a3 (by decide +kernel)
  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [3, 4] (hM 2 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 16357477 w = true
    · exact FB hN hE m l 403354 16357477 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 132 w = true
    · exact FA hN hE m l 132 524401 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 134 w = true
    · exact FA hN hE m l 134 524401 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 902 w = true
    · exact FA hN hE m l 902 16776313 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 3204 w = true
    · exact FA hN hE m l 3204 524401 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 262278 w = true
    · exact FA hN hE m l 262278 16514937 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 393350 w = true
    · exact FA hN hE m l 393350 524401 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 16275557 w = true
    · exact FB hN hE m l 403354 16275557 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 16267365 w = true
    · exact FB hN hE m l 395162 16267365 a8 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [3, 4] (hM 2 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 16357477 w = true
    · exact FB hN hE m l 403354 16357477 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 132 w = true
    · exact FA hN hE m l 132 655457 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 134 w = true
    · exact FA hN hE m l 134 655457 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 902 w = true
    · exact FA hN hE m l 902 16776313 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 3204 w = true
    · exact FA hN hE m l 3204 655457 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 262278 w = true
    · exact FA hN hE m l 262278 655457 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 16373861 w = true
    · exact FB hN hE m l 403354 16373861 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 16365669 w = true
    · exact FB hN hE m l 395162 16365669 a7 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [0, 17] (hM 4 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 16619542 w = true
      · exact FB hN hE m l 157673 16619542 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 150 w = true
      · exact FA hN hE m l 150 16777065 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 410 w = true
      · exact FA hN hE m l 410 16776805 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 916 w = true
      · exact FA hN hE m l 916 16776297 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 1432 w = true
      · exact FA hN hE m l 1432 16775783 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 8600 w = true
      · exact FA hN hE m l 8600 16768615 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 49560 w = true
      · exact FA hN hE m l 49560 16727655 a6 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [1, 5] (hM 0 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 26505 w = true
        · exact FA hN hE m l 26505 16750710 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 29065 w = true
        · exact FA hN hE m l 29065 16747638 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 32137 w = true
        · exact FA hN hE m l 32137 16745078 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 92041 w = true
        · exact FA hN hE m l 92041 16685174 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 223113 w = true
        · exact FA hN hE m l 223113 16554102 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 223177 w = true
        · exact FA hN hE m l 223177 16554038 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 2189193 w = true
        · exact FA hN hE m l 2189193 14588022 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 6383497 w = true
        · exact FA hN hE m l 6383497 10393718 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 124809 w = true
        · exact FA hN hE m l 124809 1972342 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 8464265 w = true
        · exact FA hN hE m l 8464265 2021494 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 409 w = true
        · exact FA hN hE m l 409 1966086 a10 (by decide +kernel)
        by_cases a11 : Nat.testBit 524289 w = true
        · exact FB hN hE m l 16252926 524289 a11 (by decide +kernel)
        by_cases a12 : Nat.testBit 3670017 w = true
        · exact FB hN hE m l 13107198 3670017 a12 (by decide +kernel)
        by_cases a13 : Nat.testBit 917505 w = true
        · exact FB hN hE m l 15859710 917505 a13 (by decide +kernel)
        by_cases a14 : Nat.testBit 655365 w = true
        · exact FB hN hE m l 16121850 655365 a14 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [1, 6] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 16777001 w = true
        · exact FB hN hE m l 214 16777001 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 26537 w = true
        · exact FA hN hE m l 26537 16748630 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 441 w = true
        · exact FA hN hE m l 441 1973830 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 16776741 w = true
        · exact FB hN hE m l 474 16776741 a3 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [3, 4] (hM 2 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 16357477 w = true
    · exact FB hN hE m l 403354 16357477 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 132 w = true
    · exact FA hN hE m l 132 786529 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 134 w = true
    · exact FA hN hE m l 134 786529 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 902 w = true
    · exact FA hN hE m l 902 16776313 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 3204 w = true
    · exact FA hN hE m l 3204 786529 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 16373861 w = true
    · exact FB hN hE m l 403354 16373861 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 16365669 w = true
    · exact FB hN hE m l 395162 16365669 a6 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [1, 6] (hM 5 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 26537 w = true
      · exact FA hN hE m l 26537 16748630 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 16285745 w = true
      · exact FB hN hE m l 394182 16285745 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 32169 w = true
      · exact FA hN hE m l 32169 16745046 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 92073 w = true
      · exact FA hN hE m l 92073 16685142 a3 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 4] (hM 16 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 123272 w = true
        · exact FA hN hE m l 123272 16653399 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 124296 w = true
        · exact FA hN hE m l 124296 16652375 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 124808 w = true
        · exact FA hN hE m l 124808 16652375 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 127368 w = true
        · exact FA hN hE m l 127368 16649303 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 129416 w = true
        · exact FA hN hE m l 129416 16646231 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 123274 w = true
        · exact FA hN hE m l 123274 16653429 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 123338 w = true
        · exact FA hN hE m l 123338 16653365 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 123788 w = true
        · exact FA hN hE m l 123788 16646257 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 516554 w = true
        · exact FA hN hE m l 516554 16260149 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 1434058 w = true
        · exact FA hN hE m l 1434058 15342645 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 6414730 w = true
        · exact FA hN hE m l 6414730 9313397 a10 (by decide +kernel)
        by_cases a11 : Nat.testBit 8774090 w = true
        · exact FA hN hE m l 8774090 662581 a11 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [1, 5] (hM 0 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 409 w = true
          · exact FA hN hE m l 409 16776806 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 1433 w = true
          · exact FA hN hE m l 1433 16775782 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 1945 w = true
          · exact FA hN hE m l 1945 16775270 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 4505 w = true
          · exact FA hN hE m l 4505 16772710 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 7577 w = true
          · exact FA hN hE m l 7577 16769638 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 8601 w = true
          · exact FA hN hE m l 8601 16768614 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 16793 w = true
          · exact FA hN hE m l 16793 16760422 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 92041 w = true
          · exact FA hN hE m l 92041 16685174 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 2099097 w = true
          · exact FA hN hE m l 2099097 14678118 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 6293401 w = true
          · exact FA hN hE m l 6293401 10483814 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 34713 w = true
          · exact FA hN hE m l 34713 2037862 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 8390553 w = true
          · exact FA hN hE m l 8390553 2095206 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 524289 w = true
          · exact FB hN hE m l 16252926 524289 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 3670017 w = true
          · exact FB hN hE m l 13107198 3670017 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 16653397 w = true
          · exact FB hN hE m l 123306 16653397 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 7864320 w = true
          · exact FB hN hE m l 8912895 7864320 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 8126464 w = true
          · exact FB hN hE m l 8650751 8126464 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 8257536 w = true
          · exact FB hN hE m l 8519679 8257536 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 7929856 w = true
          · exact FB hN hE m l 8847359 7929856 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16777064 w = true
          · exact FB hN hE m l 151 16777064 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 8257552 w = true
          · exact FB hN hE m l 8519663 8257552 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 8257540 w = true
          · exact FB hN hE m l 8519675 8257540 a6 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [2, 7] (hM 1 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1835010 w = true
            · exact FB hN hE m l 14942205 1835010 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 6029314 w = true
            · exact FB hN hE m l 10747901 6029314 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 8126466 w = true
            · exact FB hN hE m l 8650749 8126466 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 1966082 w = true
            · exact FB hN hE m l 14811133 1966082 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 1900546 w = true
            · exact FB hN hE m l 14876669 1900546 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 16777034 w = true
            · exact FB hN hE m l 181 16777034 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 1966098 w = true
            · exact FB hN hE m l 14811117 1966098 a6 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 19] (hM 18 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 394132 w = true
              · exact FA hN hE m l 394132 16383083 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 394164 w = true
              · exact FA hN hE m l 394164 16383051 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 394196 w = true
              · exact FA hN hE m l 394196 16383019 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 393720 w = true
              · exact FA hN hE m l 393720 16375811 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 395160 w = true
              · exact FA hN hE m l 395160 16375907 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 395396 w = true
              · exact FA hN hE m l 395396 16381819 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 399492 w = true
              · exact FA hN hE m l 399492 16377723 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 409500 w = true
              · exact FA hN hE m l 409500 16367715 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 443380 w = true
              · exact FA hN hE m l 443380 16332811 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 458900 w = true
              · exact FA hN hE m l 458900 524291 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 4597720 w = true
              · exact FA hN hE m l 4597720 11108387 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 7743448 w = true
              · exact FA hN hE m l 7743448 9011235 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 8815572 w = true
              · exact FA hN hE m l 8815572 3766315 a12 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [0, 17] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16357398 w = true
                · exact FB hN hE m l 419817 16357398 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 148 w = true
                · exact FA hN hE m l 148 524291 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 156 w = true
                · exact FA hN hE m l 156 524291 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 180 w = true
                · exact FA hN hE m l 180 524291 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 212 w = true
                · exact FA hN hE m l 212 524291 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 408 w = true
                · exact FA hN hE m l 408 524291 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 660 w = true
                · exact FA hN hE m l 660 524291 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 1180 w = true
                · exact FA hN hE m l 1180 524291 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 8340 w = true
                · exact FA hN hE m l 8340 524291 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 49300 w = true
                · exact FA hN hE m l 49300 524291 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 262618 w = true
                · exact FA hN hE m l 262618 16514597 a10 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 5] (hM 0 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 149 w = true
              · exact FA hN hE m l 149 16777066 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 157 w = true
              · exact FA hN hE m l 157 1572898 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 213 w = true
              · exact FA hN hE m l 213 16777002 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 409 w = true
              · exact FA hN hE m l 409 1572898 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 661 w = true
              · exact FA hN hE m l 661 16776554 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 1181 w = true
              · exact FA hN hE m l 1181 1572898 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 2197 w = true
              · exact FA hN hE m l 2197 16775018 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 4505 w = true
              · exact FA hN hE m l 4505 16772710 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 8341 w = true
              · exact FA hN hE m l 8341 1572898 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16533 w = true
              · exact FA hN hE m l 16533 16760682 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 32917 w = true
              · exact FA hN hE m l 32917 1572898 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 90505 w = true
              · exact FA hN hE m l 90505 16686198 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 131205 w = true
              · exact FA hN hE m l 131205 1572898 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 2097301 w = true
              · exact FA hN hE m l 2097301 14679914 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 6422677 w = true
              · exact FA hN hE m l 6422677 10092394 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 12714133 w = true
              · exact FA hN hE m l 12714133 1703786 a15 (by decide +kernel)
              by_cases a16 : Nat.testBit 524289 w = true
              · exact FB hN hE m l 16252926 524289 a16 (by decide +kernel)
              by_cases a17 : Nat.testBit 3670017 w = true
              · exact FB hN hE m l 13107198 3670017 a17 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [0, 18] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131204 w = true
                · exact FA hN hE m l 131204 16646011 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 131206 w = true
                · exact FA hN hE m l 131206 16646009 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 131220 w = true
                · exact FA hN hE m l 131220 16645995 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 131238 w = true
                · exact FA hN hE m l 131238 16645977 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 131268 w = true
                · exact FA hN hE m l 131268 16645947 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 131972 w = true
                · exact FA hN hE m l 131972 16645243 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 134804 w = true
                · exact FA hN hE m l 134804 16642411 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 135068 w = true
                · exact FA hN hE m l 135068 16638051 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 136068 w = true
                · exact FA hN hE m l 136068 16638067 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 147356 w = true
                · exact FA hN hE m l 147356 16629859 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 182168 w = true
                · exact FA hN hE m l 182168 16588865 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 196756 w = true
                · exact FA hN hE m l 196756 16547691 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 1179782 w = true
                · exact FA hN hE m l 1179782 15597433 a12 (by decide +kernel)
                by_cases a13 : Nat.testBit 6481816 w = true
                · exact FA hN hE m l 6481816 9240641 a13 (by decide +kernel)
                by_cases a14 : Nat.testBit 8554426 w = true
                · exact FA hN hE m l 8554426 8216641 a14 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
                · have hE := C m hE
                  obtain ⟨w, m, k, l, e⟩ := X [1, 19] (hM 18 (by norm_num)) (by decide)
                  by_cases a0 : Nat.testBit 262293 w = true
                  · exact FA hN hE m l 262293 16514922 a0 (by decide +kernel)
                  by_cases a1 : Nat.testBit 262357 w = true
                  · exact FA hN hE m l 262357 16514858 a1 (by decide +kernel)
                  by_cases a2 : Nat.testBit 262649 w = true
                  · exact FA hN hE m l 262649 16514566 a2 (by decide +kernel)
                  by_cases a3 : Nat.testBit 262805 w = true
                  · exact FA hN hE m l 262805 16514410 a3 (by decide +kernel)
                  by_cases a4 : Nat.testBit 263577 w = true
                  · exact FA hN hE m l 263577 16513638 a4 (by decide +kernel)
                  by_cases a5 : Nat.testBit 264341 w = true
                  · exact FA hN hE m l 264341 16512874 a5 (by decide +kernel)
                  by_cases a6 : Nat.testBit 266649 w = true
                  · exact FA hN hE m l 266649 16510566 a6 (by decide +kernel)
                  by_cases a7 : Nat.testBit 270745 w = true
                  · exact FA hN hE m l 270745 16506470 a7 (by decide +kernel)
                  by_cases a8 : Nat.testBit 278677 w = true
                  · exact FA hN hE m l 278677 16498538 a8 (by decide +kernel)
                  by_cases a9 : Nat.testBit 352649 w = true
                  · exact FA hN hE m l 352649 16424054 a9 (by decide +kernel)
                  by_cases a10 : Nat.testBit 491668 w = true
                  · exact FA hN hE m l 491668 16285547 a10 (by decide +kernel)
                  by_cases a11 : Nat.testBit 2384329 w = true
                  · exact FA hN hE m l 2384329 14392358 a11 (by decide +kernel)
                  by_cases a12 : Nat.testBit 4596184 w = true
                  · exact FA hN hE m l 4596184 11124771 a12 (by decide +kernel)
                  by_cases a13 : Nat.testBit 7741912 w = true
                  · exact FA hN hE m l 7741912 9027619 a13 (by decide +kernel)
                  by_cases a14 : Nat.testBit 8650901 w = true
                  · exact FA hN hE m l 8650901 8126314 a14 (by decide +kernel)
                  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 17] (hM 4 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 16619606 w = true
        · exact FB hN hE m l 157609 16619606 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 150 w = true
        · exact FA hN hE m l 150 16777065 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 410 w = true
        · exact FA hN hE m l 410 16776805 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 724 w = true
        · exact FA hN hE m l 724 16776489 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 1432 w = true
        · exact FA hN hE m l 1432 16775687 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 8600 w = true
        · exact FA hN hE m l 8600 16768519 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 49560 w = true
        · exact FA hN hE m l 49560 16727559 a6 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [1, 5] (hM 0 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 26505 w = true
          · exact FA hN hE m l 26505 16750710 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 29065 w = true
          · exact FA hN hE m l 29065 16747638 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 32137 w = true
          · exact FA hN hE m l 32137 16745078 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 92041 w = true
          · exact FA hN hE m l 92041 16685174 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 223113 w = true
          · exact FA hN hE m l 223113 16554102 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 2189193 w = true
          · exact FA hN hE m l 2189193 14588022 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 6383497 w = true
          · exact FA hN hE m l 6383497 10393718 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 124809 w = true
          · exact FA hN hE m l 124809 1972342 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8464265 w = true
          · exact FA hN hE m l 8464265 2021494 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 409 w = true
          · exact FA hN hE m l 409 1966086 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 524289 w = true
          · exact FB hN hE m l 16252926 524289 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 3670017 w = true
          · exact FB hN hE m l 13107198 3670017 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 917505 w = true
          · exact FB hN hE m l 15859710 917505 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 917569 w = true
          · exact FB hN hE m l 15859646 917569 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 655365 w = true
          · exact FB hN hE m l 16121850 655365 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 4] (hM 16 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 123272 w = true
        · exact FA hN hE m l 123272 16653399 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 124296 w = true
        · exact FA hN hE m l 124296 16652375 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 124808 w = true
        · exact FA hN hE m l 124808 16652375 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 127368 w = true
        · exact FA hN hE m l 127368 16649303 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 129416 w = true
        · exact FA hN hE m l 129416 16646167 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 123274 w = true
        · exact FA hN hE m l 123274 16653365 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 123338 w = true
        · exact FA hN hE m l 123338 16653365 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 123852 w = true
        · exact FA hN hE m l 123852 16646193 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 516490 w = true
        · exact FA hN hE m l 516490 16260213 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 1433994 w = true
        · exact FA hN hE m l 1433994 15342709 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 6414730 w = true
        · exact FA hN hE m l 6414730 9313333 a10 (by decide +kernel)
        by_cases a11 : Nat.testBit 8774026 w = true
        · exact FA hN hE m l 8774026 662645 a11 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [1, 5] (hM 0 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 409 w = true
          · exact FA hN hE m l 409 16776806 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 1433 w = true
          · exact FA hN hE m l 1433 16775782 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 1945 w = true
          · exact FA hN hE m l 1945 16775270 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 4505 w = true
          · exact FA hN hE m l 4505 16772710 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 7577 w = true
          · exact FA hN hE m l 7577 16769638 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 8601 w = true
          · exact FA hN hE m l 8601 16768614 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 16793 w = true
          · exact FA hN hE m l 16793 16760422 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 92041 w = true
          · exact FA hN hE m l 92041 16685174 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 2099097 w = true
          · exact FA hN hE m l 2099097 14678118 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 6293401 w = true
          · exact FA hN hE m l 6293401 10483814 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 34713 w = true
          · exact FA hN hE m l 34713 2037862 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 8390553 w = true
          · exact FA hN hE m l 8390553 2095206 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 524289 w = true
          · exact FB hN hE m l 16252926 524289 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 3670017 w = true
          · exact FB hN hE m l 13107198 3670017 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 16653397 w = true
          · exact FB hN hE m l 123306 16653397 a14 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 7864320 w = true
          · exact FB hN hE m l 8912895 7864320 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 8126464 w = true
          · exact FB hN hE m l 8650751 8126464 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 8257536 w = true
          · exact FB hN hE m l 8519679 8257536 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 7929856 w = true
          · exact FB hN hE m l 8847359 7929856 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16777064 w = true
          · exact FB hN hE m l 151 16777064 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 8257552 w = true
          · exact FB hN hE m l 8519663 8257552 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 8257540 w = true
          · exact FB hN hE m l 8519675 8257540 a6 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 18] (hM 17 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 131206 w = true
            · exact FA hN hE m l 131206 16646009 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 131222 w = true
            · exact FA hN hE m l 131222 16645993 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 131270 w = true
            · exact FA hN hE m l 131270 16645945 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 131974 w = true
            · exact FA hN hE m l 131974 16645241 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 134278 w = true
            · exact FA hN hE m l 134278 16642169 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 136070 w = true
            · exact FA hN hE m l 136070 16638065 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 133018 w = true
            · exact FA hN hE m l 133018 16638049 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 139738 w = true
            · exact FA hN hE m l 139738 16629793 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 182168 w = true
            · exact FA hN hE m l 182168 16588833 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 198552 w = true
            · exact FA hN hE m l 198552 16539681 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 1238938 w = true
            · exact FA hN hE m l 1238938 15532129 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 6481818 w = true
            · exact FA hN hE m l 6481818 9240673 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 8618900 w = true
            · exact FA hN hE m l 8618900 817193 a12 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [2, 7] (hM 1 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 1835010 w = true
              · exact FB hN hE m l 14942205 1835010 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 6029314 w = true
              · exact FB hN hE m l 10747901 6029314 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 8126466 w = true
              · exact FB hN hE m l 8650749 8126466 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 1966082 w = true
              · exact FB hN hE m l 14811133 1966082 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 1900546 w = true
              · exact FB hN hE m l 14876669 1900546 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 16776970 w = true
              · exact FB hN hE m l 245 16776970 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 1966098 w = true
              · exact FB hN hE m l 14811117 1966098 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16645131 w = true
              · exact FB hN hE m l 132068 16645131 a7 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 5] (hM 0 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 149 w = true
                · exact FA hN hE m l 149 16777066 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 157 w = true
                · exact FA hN hE m l 157 1572898 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 213 w = true
                · exact FA hN hE m l 213 16777002 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 409 w = true
                · exact FA hN hE m l 409 1572898 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 661 w = true
                · exact FA hN hE m l 661 16776554 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 1181 w = true
                · exact FA hN hE m l 1181 1572898 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 2197 w = true
                · exact FA hN hE m l 2197 16775018 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 4505 w = true
                · exact FA hN hE m l 4505 16772710 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 8341 w = true
                · exact FA hN hE m l 8341 1572898 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 16533 w = true
                · exact FA hN hE m l 16533 16760682 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 32917 w = true
                · exact FA hN hE m l 32917 1572898 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 90505 w = true
                · exact FA hN hE m l 90505 16686198 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 131205 w = true
                · exact FA hN hE m l 131205 1572898 a12 (by decide +kernel)
                by_cases a13 : Nat.testBit 2097301 w = true
                · exact FA hN hE m l 2097301 14679914 a13 (by decide +kernel)
                by_cases a14 : Nat.testBit 6291605 w = true
                · exact FA hN hE m l 6291605 10223466 a14 (by decide +kernel)
                by_cases a15 : Nat.testBit 12583061 w = true
                · exact FA hN hE m l 12583061 1834858 a15 (by decide +kernel)
                by_cases a16 : Nat.testBit 524289 w = true
                · exact FB hN hE m l 16252926 524289 a16 (by decide +kernel)
                by_cases a17 : Nat.testBit 3670017 w = true
                · exact FB hN hE m l 13107198 3670017 a17 (by decide +kernel)
                by_cases a18 : Nat.testBit 786433 w = true
                · exact FB hN hE m l 15990782 786433 a18 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | exact (a18 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 5] (hM 0 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 149 w = true
                · exact FA hN hE m l 149 16777066 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 157 w = true
                · exact FA hN hE m l 157 1572930 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 409 w = true
                · exact FA hN hE m l 409 1572930 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 661 w = true
                · exact FA hN hE m l 661 16776554 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 1181 w = true
                · exact FA hN hE m l 1181 1572930 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 2197 w = true
                · exact FA hN hE m l 2197 16775018 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 4505 w = true
                · exact FA hN hE m l 4505 16772646 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 8341 w = true
                · exact FA hN hE m l 8341 1572930 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 16793 w = true
                · exact FA hN hE m l 16793 16760358 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 32917 w = true
                · exact FA hN hE m l 32917 1572930 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 92041 w = true
                · exact FA hN hE m l 92041 16685110 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 131205 w = true
                · exact FA hN hE m l 131205 1572930 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 2097561 w = true
                · exact FA hN hE m l 2097561 14679590 a12 (by decide +kernel)
                by_cases a13 : Nat.testBit 6291865 w = true
                · exact FA hN hE m l 6291865 10485286 a13 (by decide +kernel)
                by_cases a14 : Nat.testBit 8389017 w = true
                · exact FA hN hE m l 8389017 2096678 a14 (by decide +kernel)
                by_cases a15 : Nat.testBit 524289 w = true
                · exact FB hN hE m l 16252926 524289 a15 (by decide +kernel)
                by_cases a16 : Nat.testBit 3670017 w = true
                · exact FB hN hE m l 13107198 3670017 a16 (by decide +kernel)
                by_cases a17 : Nat.testBit 786433 w = true
                · exact FB hN hE m l 15990782 786433 a17 (by decide +kernel)
                by_cases a18 : Nat.testBit 786497 w = true
                · exact FB hN hE m l 15990718 786497 a18 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | exact (a18 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [0, 17] (hM 4 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 150 w = true
              · exact FA hN hE m l 150 16777065 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 214 w = true
              · exact FA hN hE m l 214 16777001 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 410 w = true
              · exact FA hN hE m l 410 16776805 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 724 w = true
              · exact FA hN hE m l 724 16776489 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 1432 w = true
              · exact FA hN hE m l 1432 16775686 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 2260 w = true
              · exact FA hN hE m l 2260 16774953 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 4504 w = true
              · exact FA hN hE m l 4504 16772614 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 8600 w = true
              · exact FA hN hE m l 8600 16768518 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 49560 w = true
              · exact FA hN hE m l 49560 16727559 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 65944 w = true
              · exact FA hN hE m l 65944 16678407 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 262554 w = true
              · exact FA hN hE m l 262554 16514661 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 1311130 w = true
              · exact FA hN hE m l 1311130 15466085 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 6554010 w = true
              · exact FA hN hE m l 6554010 9174629 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 8421784 w = true
              · exact FA hN hE m l 8421784 2039302 a13 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 5] (hM 0 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 409 w = true
                · exact FA hN hE m l 409 16776806 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 1433 w = true
                · exact FA hN hE m l 1433 16775782 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 1945 w = true
                · exact FA hN hE m l 1945 16775270 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 4505 w = true
                · exact FA hN hE m l 4505 16772710 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 7577 w = true
                · exact FA hN hE m l 7577 16769638 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 8601 w = true
                · exact FA hN hE m l 8601 16768614 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16793 w = true
                · exact FA hN hE m l 16793 16760422 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 92041 w = true
                · exact FA hN hE m l 92041 16685174 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 157577 w = true
                · exact FA hN hE m l 157577 16619638 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 2097561 w = true
                · exact FA hN hE m l 2097561 14679654 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 6291865 w = true
                · exact FA hN hE m l 6291865 10485350 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 57753 w = true
                · exact FA hN hE m l 57753 2039398 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 8389017 w = true
                · exact FA hN hE m l 8389017 2096742 a12 (by decide +kernel)
                by_cases a13 : Nat.testBit 524289 w = true
                · exact FB hN hE m l 16252926 524289 a13 (by decide +kernel)
                by_cases a14 : Nat.testBit 3670017 w = true
                · exact FB hN hE m l 13107198 3670017 a14 (by decide +kernel)
                by_cases a15 : Nat.testBit 917505 w = true
                · exact FB hN hE m l 15859710 917505 a15 (by decide +kernel)
                by_cases a16 : Nat.testBit 917569 w = true
                · exact FB hN hE m l 15859646 917569 a16 (by decide +kernel)
                by_cases a17 : Nat.testBit 655365 w = true
                · exact FB hN hE m l 16121850 655365 a17 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 19] (hM 18 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 262649 w = true
                · exact FA hN hE m l 262649 16514566 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 264185 w = true
                · exact FA hN hE m l 264185 16513030 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 266745 w = true
                · exact FA hN hE m l 266745 16510470 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 269817 w = true
                · exact FA hN hE m l 269817 16507398 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 270841 w = true
                · exact FA hN hE m l 270841 16506374 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 279033 w = true
                · exact FA hN hE m l 279033 16498182 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 354281 w = true
                · exact FA hN hE m l 354281 16422934 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 419817 w = true
                · exact FA hN hE m l 419817 16291862 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 2516969 w = true
                · exact FA hN hE m l 2516969 14260246 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 4614121 w = true
                · exact FA hN hE m l 4614121 10065942 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 8792041 w = true
                · exact FA hN hE m l 8792041 1693718 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 518121 w = true
                · exact FA hN hE m l 518121 1579030 a11 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
                · have hE := C m hE
                  obtain ⟨w, m, k, l, e⟩ := X [2, 7] (hM 1 (by norm_num)) (by decide)
                  by_cases a0 : Nat.testBit 1572866 w = true
                  · exact FB hN hE m l 15204349 1572866 a0 (by decide +kernel)
                  by_cases a1 : Nat.testBit 5767170 w = true
                  · exact FB hN hE m l 11010045 5767170 a1 (by decide +kernel)
                  by_cases a2 : Nat.testBit 7864322 w = true
                  · exact FB hN hE m l 8912893 7864322 a2 (by decide +kernel)
                  by_cases a3 : Nat.testBit 1835010 w = true
                  · exact FB hN hE m l 14942205 1835010 a3 (by decide +kernel)
                  by_cases a4 : Nat.testBit 1703938 w = true
                  · exact FB hN hE m l 15073277 1703938 a4 (by decide +kernel)
                  by_cases a5 : Nat.testBit 1638402 w = true
                  · exact FB hN hE m l 15138813 1638402 a5 (by decide +kernel)
                  by_cases a6 : Nat.testBit 16776970 w = true
                  · exact FB hN hE m l 245 16776970 a6 (by decide +kernel)
                  by_cases a7 : Nat.testBit 1572930 w = true
                  · exact FB hN hE m l 15204285 1572930 a7 (by decide +kernel)
                  by_cases a8 : Nat.testBit 1572882 w = true
                  · exact FB hN hE m l 15204333 1572882 a8 (by decide +kernel)
                  by_cases a9 : Nat.testBit 16383082 w = true
                  · exact FB hN hE m l 394116 16383082 a9 (by decide +kernel)
                  by_cases a10 : Nat.testBit 524291 w = true
                  · exact FB hN hE m l 16252924 524291 a10 (by decide +kernel)
                  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
                · have hE := C m hE
                  obtain ⟨w, m, k, l, e⟩ := X [2, 7] (hM 1 (by norm_num)) (by decide)
                  by_cases a0 : Nat.testBit 1835010 w = true
                  · exact FB hN hE m l 14942205 1835010 a0 (by decide +kernel)
                  by_cases a1 : Nat.testBit 6029314 w = true
                  · exact FB hN hE m l 10747901 6029314 a1 (by decide +kernel)
                  by_cases a2 : Nat.testBit 8126466 w = true
                  · exact FB hN hE m l 8650749 8126466 a2 (by decide +kernel)
                  by_cases a3 : Nat.testBit 1966082 w = true
                  · exact FB hN hE m l 14811133 1966082 a3 (by decide +kernel)
                  by_cases a4 : Nat.testBit 1900546 w = true
                  · exact FB hN hE m l 14876669 1900546 a4 (by decide +kernel)
                  by_cases a5 : Nat.testBit 16776970 w = true
                  · exact FB hN hE m l 245 16776970 a5 (by decide +kernel)
                  by_cases a6 : Nat.testBit 1835026 w = true
                  · exact FB hN hE m l 14942189 1835026 a6 (by decide +kernel)
                  by_cases a7 : Nat.testBit 9015387 w = true
                  · exact FB hN hE m l 7737220 9015387 a7 (by decide +kernel)
                  by_cases a8 : Nat.testBit 524323 w = true
                  · exact FB hN hE m l 16252892 524323 a8 (by decide +kernel)
                  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [1, 6] (hM 5 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 16416817 w = true
      · exact FB hN hE m l 263110 16416817 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 26537 w = true
      · exact FA hN hE m l 26537 16748630 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 32169 w = true
      · exact FA hN hE m l 32169 16745046 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 92073 w = true
      · exact FA hN hE m l 92073 16685142 a3 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 4] (hM 16 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 123272 w = true
        · exact FA hN hE m l 123272 16653399 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 124296 w = true
        · exact FA hN hE m l 124296 16652375 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 124808 w = true
        · exact FA hN hE m l 124808 16652375 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 127368 w = true
        · exact FA hN hE m l 127368 16649303 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 129416 w = true
        · exact FA hN hE m l 129416 16646231 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 123274 w = true
        · exact FA hN hE m l 123274 16653429 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 123338 w = true
        · exact FA hN hE m l 123338 16653365 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 123788 w = true
        · exact FA hN hE m l 123788 16646257 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 516554 w = true
        · exact FA hN hE m l 516554 16260149 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 1434058 w = true
        · exact FA hN hE m l 1434058 15342645 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 6414730 w = true
        · exact FA hN hE m l 6414730 9313397 a10 (by decide +kernel)
        by_cases a11 : Nat.testBit 8774090 w = true
        · exact FA hN hE m l 8774090 662581 a11 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [1, 5] (hM 0 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 409 w = true
          · exact FA hN hE m l 409 16776806 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 1433 w = true
          · exact FA hN hE m l 1433 16775782 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 1945 w = true
          · exact FA hN hE m l 1945 16775270 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 4505 w = true
          · exact FA hN hE m l 4505 16772710 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 7577 w = true
          · exact FA hN hE m l 7577 16769638 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 8601 w = true
          · exact FA hN hE m l 8601 16768614 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 16793 w = true
          · exact FA hN hE m l 16793 16760422 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 92041 w = true
          · exact FA hN hE m l 92041 16685174 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 131481 w = true
          · exact FA hN hE m l 131481 16645734 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 2097561 w = true
          · exact FA hN hE m l 2097561 14679654 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 6291865 w = true
          · exact FA hN hE m l 6291865 10485350 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 57753 w = true
          · exact FA hN hE m l 57753 2039398 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 8389017 w = true
          · exact FA hN hE m l 8389017 2096742 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 524289 w = true
          · exact FB hN hE m l 16252926 524289 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 3670017 w = true
          · exact FB hN hE m l 13107198 3670017 a14 (by decide +kernel)
          by_cases a15 : Nat.testBit 16653397 w = true
          · exact FB hN hE m l 123306 16653397 a15 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 7864320 w = true
          · exact FB hN hE m l 8912895 7864320 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 8126464 w = true
          · exact FB hN hE m l 8650751 8126464 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 8257536 w = true
          · exact FB hN hE m l 8519679 8257536 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 7929856 w = true
          · exact FB hN hE m l 8847359 7929856 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16777064 w = true
          · exact FB hN hE m l 151 16777064 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 8257552 w = true
          · exact FB hN hE m l 8519663 8257552 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 8126468 w = true
          · exact FB hN hE m l 8650747 8126468 a6 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [2, 7] (hM 1 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 1835010 w = true
            · exact FB hN hE m l 14942205 1835010 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 6029314 w = true
            · exact FB hN hE m l 10747901 6029314 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 8126466 w = true
            · exact FB hN hE m l 8650749 8126466 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 1966082 w = true
            · exact FB hN hE m l 14811133 1966082 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 1900546 w = true
            · exact FB hN hE m l 14876669 1900546 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 16777034 w = true
            · exact FB hN hE m l 181 16777034 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 1966098 w = true
            · exact FB hN hE m l 14811117 1966098 a6 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [0, 18] (hM 17 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 131220 w = true
              · exact FA hN hE m l 131220 16645995 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 131228 w = true
              · exact FA hN hE m l 131228 524291 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 131222 w = true
              · exact FA hN hE m l 131222 16645993 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 131252 w = true
              · exact FA hN hE m l 131252 16645963 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 131284 w = true
              · exact FA hN hE m l 131284 16645931 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 131480 w = true
              · exact FA hN hE m l 131480 524291 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 131732 w = true
              · exact FA hN hE m l 131732 16645483 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 132252 w = true
              · exact FA hN hE m l 132252 524291 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 133268 w = true
              · exact FA hN hE m l 133268 16643947 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 135576 w = true
              · exact FA hN hE m l 135576 16641639 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 139412 w = true
              · exact FA hN hE m l 139412 524291 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 180632 w = true
              · exact FA hN hE m l 180632 16596551 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 196756 w = true
              · exact FA hN hE m l 196756 524291 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 1179798 w = true
              · exact FA hN hE m l 1179798 15597417 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 6422936 w = true
              · exact FA hN hE m l 6422936 10354246 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 8552596 w = true
              · exact FA hN hE m l 8552596 524291 a15 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [1, 19] (hM 18 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 262276 w = true
                · exact FA hN hE m l 262276 524291 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 262308 w = true
                · exact FA hN hE m l 262308 524291 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 262340 w = true
                · exact FA hN hE m l 262340 524291 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 263044 w = true
                · exact FA hN hE m l 263044 16514171 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 265348 w = true
                · exact FA hN hE m l 265348 16511083 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 266372 w = true
                · exact FA hN hE m l 266372 524291 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 288745 w = true
                · exact FA hN hE m l 288745 16482326 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 354281 w = true
                · exact FA hN hE m l 354281 16422934 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 492532 w = true
                · exact FA hN hE m l 492532 16283659 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 2385897 w = true
                · exact FA hN hE m l 2385897 14391318 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 4483049 w = true
                · exact FA hN hE m l 4483049 10197014 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 7602308 w = true
                · exact FA hN hE m l 7602308 524291 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 8660969 w = true
                · exact FA hN hE m l 8660969 8116246 a12 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 5] (hM 0 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 149 w = true
              · exact FA hN hE m l 149 16777066 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 157 w = true
              · exact FA hN hE m l 157 1572898 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 213 w = true
              · exact FA hN hE m l 213 16777002 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 409 w = true
              · exact FA hN hE m l 409 1572898 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 661 w = true
              · exact FA hN hE m l 661 16776554 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 1181 w = true
              · exact FA hN hE m l 1181 1572898 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 2197 w = true
              · exact FA hN hE m l 2197 16775018 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 4505 w = true
              · exact FA hN hE m l 4505 16772710 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 8341 w = true
              · exact FA hN hE m l 8341 1572898 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 16533 w = true
              · exact FA hN hE m l 16533 16760682 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 32917 w = true
              · exact FA hN hE m l 32917 1572898 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 90505 w = true
              · exact FA hN hE m l 90505 16686198 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 131221 w = true
              · exact FA hN hE m l 131221 16645994 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 2097301 w = true
              · exact FA hN hE m l 2097301 14679914 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 6422677 w = true
              · exact FA hN hE m l 6422677 10092394 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 12714133 w = true
              · exact FA hN hE m l 12714133 1703786 a15 (by decide +kernel)
              by_cases a16 : Nat.testBit 524289 w = true
              · exact FB hN hE m l 16252926 524289 a16 (by decide +kernel)
              by_cases a17 : Nat.testBit 3670017 w = true
              · exact FB hN hE m l 13107198 3670017 a17 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [0, 18] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131220 w = true
                · exact FA hN hE m l 131220 16645995 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 131222 w = true
                · exact FA hN hE m l 131222 16645993 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 131254 w = true
                · exact FA hN hE m l 131254 16645961 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 131284 w = true
                · exact FA hN hE m l 131284 16645931 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 131480 w = true
                · exact FA hN hE m l 131480 16645735 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 131732 w = true
                · exact FA hN hE m l 131732 16645483 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 132504 w = true
                · exact FA hN hE m l 132504 16644711 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 133268 w = true
                · exact FA hN hE m l 133268 16643947 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 135576 w = true
                · exact FA hN hE m l 135576 16641639 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 139672 w = true
                · exact FA hN hE m l 139672 16637543 a9 (by decide +kernel)
                by_cases a10 : Nat.testBit 180632 w = true
                · exact FA hN hE m l 180632 16596551 a10 (by decide +kernel)
                by_cases a11 : Nat.testBit 196756 w = true
                · exact FA hN hE m l 196756 16547691 a11 (by decide +kernel)
                by_cases a12 : Nat.testBit 1179798 w = true
                · exact FA hN hE m l 1179798 15597417 a12 (by decide +kernel)
                by_cases a13 : Nat.testBit 6422936 w = true
                · exact FA hN hE m l 6422936 10354246 a13 (by decide +kernel)
                by_cases a14 : Nat.testBit 8577432 w = true
                · exact FA hN hE m l 8577432 8199750 a14 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
                · have hE := C m hE
                  obtain ⟨w, m, k, l, e⟩ := X [1, 19] (hM 18 (by norm_num)) (by decide)
                  by_cases a0 : Nat.testBit 262276 w = true
                  · exact FA hN hE m l 262276 16514939 a0 (by decide +kernel)
                  by_cases a1 : Nat.testBit 262277 w = true
                  · exact FA hN hE m l 262277 16514938 a1 (by decide +kernel)
                  by_cases a2 : Nat.testBit 262293 w = true
                  · exact FA hN hE m l 262293 16514922 a2 (by decide +kernel)
                  by_cases a3 : Nat.testBit 262340 w = true
                  · exact FA hN hE m l 262340 16514875 a3 (by decide +kernel)
                  by_cases a4 : Nat.testBit 263044 w = true
                  · exact FA hN hE m l 263044 16514171 a4 (by decide +kernel)
                  by_cases a5 : Nat.testBit 265348 w = true
                  · exact FA hN hE m l 265348 16511099 a5 (by decide +kernel)
                  by_cases a6 : Nat.testBit 267140 w = true
                  · exact FA hN hE m l 267140 16506995 a6 (by decide +kernel)
                  by_cases a7 : Nat.testBit 264089 w = true
                  · exact FA hN hE m l 264089 16506978 a7 (by decide +kernel)
                  by_cases a8 : Nat.testBit 274389 w = true
                  · exact FA hN hE m l 274389 16498722 a8 (by decide +kernel)
                  by_cases a9 : Nat.testBit 288745 w = true
                  · exact FA hN hE m l 288745 16486422 a9 (by decide +kernel)
                  by_cases a10 : Nat.testBit 327813 w = true
                  · exact FA hN hE m l 327813 16449402 a10 (by decide +kernel)
                  by_cases a11 : Nat.testBit 491668 w = true
                  · exact FA hN hE m l 491668 16285547 a11 (by decide +kernel)
                  by_cases a12 : Nat.testBit 2385865 w = true
                  · exact FA hN hE m l 2385865 14391350 a12 (by decide +kernel)
                  by_cases a13 : Nat.testBit 4483017 w = true
                  · exact FA hN hE m l 4483017 10197046 a13 (by decide +kernel)
                  by_cases a14 : Nat.testBit 7743448 w = true
                  · exact FA hN hE m l 7743448 9011235 a14 (by decide +kernel)
                  by_cases a15 : Nat.testBit 8650885 w = true
                  · exact FA hN hE m l 8650885 8126330 a15 (by decide +kernel)
                  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 4] (hM 16 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 123272 w = true
        · exact FA hN hE m l 123272 16653399 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 124296 w = true
        · exact FA hN hE m l 124296 16652375 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 124808 w = true
        · exact FA hN hE m l 124808 16652375 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 127368 w = true
        · exact FA hN hE m l 127368 16649303 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 129416 w = true
        · exact FA hN hE m l 129416 16646167 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 123274 w = true
        · exact FA hN hE m l 123274 16653365 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 123338 w = true
        · exact FA hN hE m l 123338 16653365 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 123852 w = true
        · exact FA hN hE m l 123852 16646193 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 516490 w = true
        · exact FA hN hE m l 516490 16260213 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 1433994 w = true
        · exact FA hN hE m l 1433994 15342709 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 6414730 w = true
        · exact FA hN hE m l 6414730 9313333 a10 (by decide +kernel)
        by_cases a11 : Nat.testBit 8774026 w = true
        · exact FA hN hE m l 8774026 662645 a11 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [1, 5] (hM 0 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 409 w = true
          · exact FA hN hE m l 409 16776806 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 1433 w = true
          · exact FA hN hE m l 1433 16775782 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 1945 w = true
          · exact FA hN hE m l 1945 16775270 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 4505 w = true
          · exact FA hN hE m l 4505 16772710 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 7577 w = true
          · exact FA hN hE m l 7577 16769638 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 8601 w = true
          · exact FA hN hE m l 8601 16768614 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 16793 w = true
          · exact FA hN hE m l 16793 16760422 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 92041 w = true
          · exact FA hN hE m l 92041 16685174 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 131481 w = true
          · exact FA hN hE m l 131481 16645734 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 2097561 w = true
          · exact FA hN hE m l 2097561 14679654 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 6291865 w = true
          · exact FA hN hE m l 6291865 10485350 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 57753 w = true
          · exact FA hN hE m l 57753 2039398 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 8389017 w = true
          · exact FA hN hE m l 8389017 2096742 a12 (by decide +kernel)
          by_cases a13 : Nat.testBit 524289 w = true
          · exact FB hN hE m l 16252926 524289 a13 (by decide +kernel)
          by_cases a14 : Nat.testBit 3670017 w = true
          · exact FB hN hE m l 13107198 3670017 a14 (by decide +kernel)
          by_cases a15 : Nat.testBit 16653397 w = true
          · exact FB hN hE m l 123306 16653397 a15 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 7864320 w = true
          · exact FB hN hE m l 8912895 7864320 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 8126464 w = true
          · exact FB hN hE m l 8650751 8126464 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 8257536 w = true
          · exact FB hN hE m l 8519679 8257536 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 7929856 w = true
          · exact FB hN hE m l 8847359 7929856 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16777064 w = true
          · exact FB hN hE m l 151 16777064 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 8257552 w = true
          · exact FB hN hE m l 8519663 8257552 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 8126468 w = true
          · exact FB hN hE m l 8650747 8126468 a6 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 18] (hM 17 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 131222 w = true
            · exact FA hN hE m l 131222 16645993 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 131286 w = true
            · exact FA hN hE m l 131286 16645929 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 131482 w = true
            · exact FA hN hE m l 131482 16645733 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 131796 w = true
            · exact FA hN hE m l 131796 16645417 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 132504 w = true
            · exact FA hN hE m l 132504 16644614 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 133332 w = true
            · exact FA hN hE m l 133332 16643881 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 135576 w = true
            · exact FA hN hE m l 135576 16641542 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 139672 w = true
            · exact FA hN hE m l 139672 16637446 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 180632 w = true
            · exact FA hN hE m l 180632 16596487 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 197016 w = true
            · exact FA hN hE m l 197016 16547335 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 1238938 w = true
            · exact FA hN hE m l 1238938 15538277 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 6481818 w = true
            · exact FA hN hE m l 6481818 9246821 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 8552856 w = true
            · exact FA hN hE m l 8552856 1908230 a12 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [1, 5] (hM 0 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 409 w = true
              · exact FA hN hE m l 409 16776806 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 1433 w = true
              · exact FA hN hE m l 1433 16775782 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 1945 w = true
              · exact FA hN hE m l 1945 16775270 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 4505 w = true
              · exact FA hN hE m l 4505 16772710 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 7577 w = true
              · exact FA hN hE m l 7577 16769638 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 8601 w = true
              · exact FA hN hE m l 8601 16768614 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 16793 w = true
              · exact FA hN hE m l 16793 16760422 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 92041 w = true
              · exact FA hN hE m l 92041 16685174 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 131481 w = true
              · exact FA hN hE m l 131481 16645734 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 2097561 w = true
              · exact FA hN hE m l 2097561 14679654 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 6291865 w = true
              · exact FA hN hE m l 6291865 10485350 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 57753 w = true
              · exact FA hN hE m l 57753 2039398 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 8389017 w = true
              · exact FA hN hE m l 8389017 2096742 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 524289 w = true
              · exact FB hN hE m l 16252926 524289 a13 (by decide +kernel)
              by_cases a14 : Nat.testBit 3670017 w = true
              · exact FB hN hE m l 13107198 3670017 a14 (by decide +kernel)
              by_cases a15 : Nat.testBit 786433 w = true
              · exact FB hN hE m l 15990782 786433 a15 (by decide +kernel)
              by_cases a16 : Nat.testBit 786497 w = true
              · exact FB hN hE m l 15990718 786497 a16 (by decide +kernel)
              by_cases a17 : Nat.testBit 786437 w = true
              · exact FB hN hE m l 15990778 786437 a17 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [0, 22] (hM 21 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 3670016 w = true
              · exact FB hN hE m l 13107199 3670016 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 3932160 w = true
              · exact FB hN hE m l 12845055 3932160 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 3801088 w = true
              · exact FB hN hE m l 12976127 3801088 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 3735552 w = true
              · exact FB hN hE m l 13041663 3735552 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 12304400 w = true
              · exact FB hN hE m l 263046 12304400 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 12165120 w = true
              · exact FB hN hE m l 4612095 12165120 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 3932224 w = true
              · exact FB hN hE m l 12844991 3932224 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 3932192 w = true
              · exact FB hN hE m l 12845023 3932192 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 12290164 w = true
              · exact FB hN hE m l 288651 12290164 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 12294260 w = true
              · exact FB hN hE m l 288651 12294260 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 12290676 w = true
              · exact FB hN hE m l 288139 12290676 a10 (by decide +kernel)
              by_cases a11 : Nat.testBit 12291188 w = true
              · exact FB hN hE m l 287115 12291188 a11 (by decide +kernel)
              by_cases a12 : Nat.testBit 12165128 w = true
              · exact FB hN hE m l 394118 12165128 a12 (by decide +kernel)
              by_cases a13 : Nat.testBit 12166920 w = true
              · exact FB hN hE m l 393350 12166920 a13 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [2, 7] (hM 1 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 1835010 w = true
                · exact FB hN hE m l 14942205 1835010 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 6029314 w = true
                · exact FB hN hE m l 10747901 6029314 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 3932162 w = true
                · exact FB hN hE m l 12845053 3932162 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 1966082 w = true
                · exact FB hN hE m l 14811133 1966082 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 1900546 w = true
                · exact FB hN hE m l 14876669 1900546 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16776970 w = true
                · exact FB hN hE m l 245 16776970 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 1966098 w = true
                · exact FB hN hE m l 14811117 1966098 a6 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
                · have hE := C m hE
                  obtain ⟨w, m, k, l, e⟩ := X [1, 19] (hM 18 (by norm_num)) (by decide)
                  by_cases a0 : Nat.testBit 262276 w = true
                  · exact FA hN hE m l 262276 524291 a0 (by decide +kernel)
                  by_cases a1 : Nat.testBit 262308 w = true
                  · exact FA hN hE m l 262308 524291 a1 (by decide +kernel)
                  by_cases a2 : Nat.testBit 262340 w = true
                  · exact FA hN hE m l 262340 524291 a2 (by decide +kernel)
                  by_cases a3 : Nat.testBit 263044 w = true
                  · exact FA hN hE m l 263044 16514171 a3 (by decide +kernel)
                  by_cases a4 : Nat.testBit 265348 w = true
                  · exact FA hN hE m l 265348 16511083 a4 (by decide +kernel)
                  by_cases a5 : Nat.testBit 266372 w = true
                  · exact FA hN hE m l 266372 524291 a5 (by decide +kernel)
                  by_cases a6 : Nat.testBit 288681 w = true
                  · exact FA hN hE m l 288681 16482390 a6 (by decide +kernel)
                  by_cases a7 : Nat.testBit 354217 w = true
                  · exact FA hN hE m l 354217 16422998 a7 (by decide +kernel)
                  by_cases a8 : Nat.testBit 492468 w = true
                  · exact FA hN hE m l 492468 16283723 a8 (by decide +kernel)
                  by_cases a9 : Nat.testBit 2385833 w = true
                  · exact FA hN hE m l 2385833 14391382 a9 (by decide +kernel)
                  by_cases a10 : Nat.testBit 6694808 w = true
                  · exact FA hN hE m l 6694808 10059779 a10 (by decide +kernel)
                  by_cases a11 : Nat.testBit 7602308 w = true
                  · exact FA hN hE m l 7602308 524291 a11 (by decide +kernel)
                  by_cases a12 : Nat.testBit 8660905 w = true
                  · exact FA hN hE m l 8660905 8116310 a12 (by decide +kernel)
                  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
                · have hE := C m hE
                  obtain ⟨w, m, k, l, e⟩ := X [1, 19] (hM 18 (by norm_num)) (by decide)
                  by_cases a0 : Nat.testBit 262276 w = true
                  · exact FA hN hE m l 262276 16514939 a0 (by decide +kernel)
                  by_cases a1 : Nat.testBit 262340 w = true
                  · exact FA hN hE m l 262340 16514874 a1 (by decide +kernel)
                  by_cases a2 : Nat.testBit 263044 w = true
                  · exact FA hN hE m l 263044 16514107 a2 (by decide +kernel)
                  by_cases a3 : Nat.testBit 265348 w = true
                  · exact FA hN hE m l 265348 16511018 a3 (by decide +kernel)
                  by_cases a4 : Nat.testBit 267140 w = true
                  · exact FA hN hE m l 267140 16506931 a4 (by decide +kernel)
                  by_cases a5 : Nat.testBit 288681 w = true
                  · exact FA hN hE m l 288681 16482326 a5 (by decide +kernel)
                  by_cases a6 : Nat.testBit 354217 w = true
                  · exact FA hN hE m l 354217 16422998 a6 (by decide +kernel)
                  by_cases a7 : Nat.testBit 492436 w = true
                  · exact FA hN hE m l 492436 16283755 a7 (by decide +kernel)
                  by_cases a8 : Nat.testBit 2385833 w = true
                  · exact FA hN hE m l 2385833 14391382 a8 (by decide +kernel)
                  by_cases a9 : Nat.testBit 6694808 w = true
                  · exact FA hN hE m l 6694808 10059810 a9 (by decide +kernel)
                  by_cases a10 : Nat.testBit 7743384 w = true
                  · exact FA hN hE m l 7743384 9011235 a10 (by decide +kernel)
                  by_cases a11 : Nat.testBit 8660905 w = true
                  · exact FA hN hE m l 8660905 8116310 a11 (by decide +kernel)
                  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
                · have hE := C m hE
                  obtain ⟨w, m, k, l, e⟩ := X [1, 19] (hM 18 (by norm_num)) (by decide)
                  by_cases a0 : Nat.testBit 262276 w = true
                  · exact FA hN hE m l 262276 16514939 a0 (by decide +kernel)
                  by_cases a1 : Nat.testBit 262308 w = true
                  · exact FA hN hE m l 262308 16514907 a1 (by decide +kernel)
                  by_cases a2 : Nat.testBit 262309 w = true
                  · exact FA hN hE m l 262309 16514906 a2 (by decide +kernel)
                  by_cases a3 : Nat.testBit 262325 w = true
                  · exact FA hN hE m l 262325 16514890 a3 (by decide +kernel)
                  by_cases a4 : Nat.testBit 263076 w = true
                  · exact FA hN hE m l 263076 16514139 a4 (by decide +kernel)
                  by_cases a5 : Nat.testBit 265380 w = true
                  · exact FA hN hE m l 265380 16511067 a5 (by decide +kernel)
                  by_cases a6 : Nat.testBit 267172 w = true
                  · exact FA hN hE m l 267172 16506963 a6 (by decide +kernel)
                  by_cases a7 : Nat.testBit 264121 w = true
                  · exact FA hN hE m l 264121 16506946 a7 (by decide +kernel)
                  by_cases a8 : Nat.testBit 274357 w = true
                  · exact FA hN hE m l 274357 16498754 a8 (by decide +kernel)
                  by_cases a9 : Nat.testBit 288745 w = true
                  · exact FA hN hE m l 288745 16486422 a9 (by decide +kernel)
                  by_cases a10 : Nat.testBit 327845 w = true
                  · exact FA hN hE m l 327845 16449370 a10 (by decide +kernel)
                  by_cases a11 : Nat.testBit 491668 w = true
                  · exact FA hN hE m l 491668 16285547 a11 (by decide +kernel)
                  by_cases a12 : Nat.testBit 2385833 w = true
                  · exact FA hN hE m l 2385833 14391382 a12 (by decide +kernel)
                  by_cases a13 : Nat.testBit 6694808 w = true
                  · exact FA hN hE m l 6694808 10059842 a13 (by decide +kernel)
                  by_cases a14 : Nat.testBit 7743384 w = true
                  · exact FA hN hE m l 7743384 9011299 a14 (by decide +kernel)
                  by_cases a15 : Nat.testBit 8650917 w = true
                  · exact FA hN hE m l 8650917 8126298 a15 (by decide +kernel)
                  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [2, 7] (hM 1 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 1835010 w = true
                · exact FB hN hE m l 14942205 1835010 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 6029314 w = true
                · exact FB hN hE m l 10747901 6029314 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 8126466 w = true
                · exact FB hN hE m l 8650749 8126466 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 1966082 w = true
                · exact FB hN hE m l 14811133 1966082 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 1900546 w = true
                · exact FB hN hE m l 14876669 1900546 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16776970 w = true
                · exact FB hN hE m l 245 16776970 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 1966098 w = true
                · exact FB hN hE m l 14811117 1966098 a6 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
                · have hE := C m hE
                  obtain ⟨w, m, k, l, e⟩ := X [1, 19] (hM 18 (by norm_num)) (by decide)
                  by_cases a0 : Nat.testBit 262276 w = true
                  · exact FA hN hE m l 262276 524291 a0 (by decide +kernel)
                  by_cases a1 : Nat.testBit 262308 w = true
                  · exact FA hN hE m l 262308 524291 a1 (by decide +kernel)
                  by_cases a2 : Nat.testBit 262340 w = true
                  · exact FA hN hE m l 262340 524291 a2 (by decide +kernel)
                  by_cases a3 : Nat.testBit 263044 w = true
                  · exact FA hN hE m l 263044 16514171 a3 (by decide +kernel)
                  by_cases a4 : Nat.testBit 265348 w = true
                  · exact FA hN hE m l 265348 16511083 a4 (by decide +kernel)
                  by_cases a5 : Nat.testBit 266372 w = true
                  · exact FA hN hE m l 266372 524291 a5 (by decide +kernel)
                  by_cases a6 : Nat.testBit 288681 w = true
                  · exact FA hN hE m l 288681 16482390 a6 (by decide +kernel)
                  by_cases a7 : Nat.testBit 354217 w = true
                  · exact FA hN hE m l 354217 16422998 a7 (by decide +kernel)
                  by_cases a8 : Nat.testBit 492468 w = true
                  · exact FA hN hE m l 492468 16283723 a8 (by decide +kernel)
                  by_cases a9 : Nat.testBit 2385833 w = true
                  · exact FA hN hE m l 2385833 14391382 a9 (by decide +kernel)
                  by_cases a10 : Nat.testBit 3408004 w = true
                  · exact FA hN hE m l 3408004 524291 a10 (by decide +kernel)
                  by_cases a11 : Nat.testBit 4456580 w = true
                  · exact FA hN hE m l 4456580 524291 a11 (by decide +kernel)
                  by_cases a12 : Nat.testBit 8660905 w = true
                  · exact FA hN hE m l 8660905 8116310 a12 (by decide +kernel)
                  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
                · have hE := C m hE
                  obtain ⟨w, m, k, l, e⟩ := X [1, 19] (hM 18 (by norm_num)) (by decide)
                  by_cases a0 : Nat.testBit 262276 w = true
                  · exact FA hN hE m l 262276 16514939 a0 (by decide +kernel)
                  by_cases a1 : Nat.testBit 262340 w = true
                  · exact FA hN hE m l 262340 16514874 a1 (by decide +kernel)
                  by_cases a2 : Nat.testBit 263044 w = true
                  · exact FA hN hE m l 263044 16514107 a2 (by decide +kernel)
                  by_cases a3 : Nat.testBit 265348 w = true
                  · exact FA hN hE m l 265348 16511018 a3 (by decide +kernel)
                  by_cases a4 : Nat.testBit 267140 w = true
                  · exact FA hN hE m l 267140 16506931 a4 (by decide +kernel)
                  by_cases a5 : Nat.testBit 288681 w = true
                  · exact FA hN hE m l 288681 16482326 a5 (by decide +kernel)
                  by_cases a6 : Nat.testBit 354217 w = true
                  · exact FA hN hE m l 354217 16422998 a6 (by decide +kernel)
                  by_cases a7 : Nat.testBit 492436 w = true
                  · exact FA hN hE m l 492436 16283755 a7 (by decide +kernel)
                  by_cases a8 : Nat.testBit 2385833 w = true
                  · exact FA hN hE m l 2385833 14391382 a8 (by decide +kernel)
                  by_cases a9 : Nat.testBit 3549080 w = true
                  · exact FA hN hE m l 3549080 13205603 a9 (by decide +kernel)
                  by_cases a10 : Nat.testBit 4456580 w = true
                  · exact FA hN hE m l 4456580 12320635 a10 (by decide +kernel)
                  by_cases a11 : Nat.testBit 8660905 w = true
                  · exact FA hN hE m l 8660905 8116310 a11 (by decide +kernel)
                  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
                · have hE := C m hE
                  obtain ⟨w, m, k, l, e⟩ := X [1, 19] (hM 18 (by norm_num)) (by decide)
                  by_cases a0 : Nat.testBit 262276 w = true
                  · exact FA hN hE m l 262276 16514939 a0 (by decide +kernel)
                  by_cases a1 : Nat.testBit 262308 w = true
                  · exact FA hN hE m l 262308 16514907 a1 (by decide +kernel)
                  by_cases a2 : Nat.testBit 262309 w = true
                  · exact FA hN hE m l 262309 16514906 a2 (by decide +kernel)
                  by_cases a3 : Nat.testBit 262325 w = true
                  · exact FA hN hE m l 262325 16514890 a3 (by decide +kernel)
                  by_cases a4 : Nat.testBit 263076 w = true
                  · exact FA hN hE m l 263076 16514139 a4 (by decide +kernel)
                  by_cases a5 : Nat.testBit 265380 w = true
                  · exact FA hN hE m l 265380 16511067 a5 (by decide +kernel)
                  by_cases a6 : Nat.testBit 267172 w = true
                  · exact FA hN hE m l 267172 16506963 a6 (by decide +kernel)
                  by_cases a7 : Nat.testBit 264121 w = true
                  · exact FA hN hE m l 264121 16506946 a7 (by decide +kernel)
                  by_cases a8 : Nat.testBit 274357 w = true
                  · exact FA hN hE m l 274357 16498754 a8 (by decide +kernel)
                  by_cases a9 : Nat.testBit 288745 w = true
                  · exact FA hN hE m l 288745 16486422 a9 (by decide +kernel)
                  by_cases a10 : Nat.testBit 327845 w = true
                  · exact FA hN hE m l 327845 16449370 a10 (by decide +kernel)
                  by_cases a11 : Nat.testBit 491668 w = true
                  · exact FA hN hE m l 491668 16285547 a11 (by decide +kernel)
                  by_cases a12 : Nat.testBit 2385833 w = true
                  · exact FA hN hE m l 2385833 14391382 a12 (by decide +kernel)
                  by_cases a13 : Nat.testBit 3549080 w = true
                  · exact FA hN hE m l 3549080 13205603 a13 (by decide +kernel)
                  by_cases a14 : Nat.testBit 4456580 w = true
                  · exact FA hN hE m l 4456580 12320635 a14 (by decide +kernel)
                  by_cases a15 : Nat.testBit 8650917 w = true
                  · exact FA hN hE m l 8650917 8126298 a15 (by decide +kernel)
                  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | skip
