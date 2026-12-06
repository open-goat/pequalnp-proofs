import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29462

def ok (n : ℕ) (N : List (List ℕ)) (E : List (ℕ × ℕ)) (A : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || (List.range n).any (fun w =>
    A.testBit w && (decide (w ∈ N.getD u []) || decide ((u, w) ∈ E))))

def dj (n A B : ℕ) : Bool := (List.range n).all (fun u => !(A.testBit u && B.testBit u))

theorem ex (K L : List ℕ) (hc : K.toFinset.card < L.toFinset.card) : ∃ w ∈ L, w ∉ K := by
  by_contra h
  push_neg at h
  have hs : L.toFinset ⊆ K.toFinset := fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx))
  exact absurd (Finset.card_le_card hs) (by omega)

theorem consE {M : List (List ℕ)} {v w : ℕ} {E : List (ℕ × ℕ)} (hw : w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) : ∀ a b, (a, b) ∈ (v, w) :: E → b ∈ M.getD a [] := by
  intro a b h
  rcases List.mem_cons.mp h with h | h
  · cases h; exact hw
  · exact hE a b h

theorem walk (M N : List (List ℕ)) (n : ℕ) (E : List (ℕ × ℕ)) (A s0 : ℕ)
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a [])
    (hok : ok n N E A = true) (hs : A.testBit s0 = true) (hs0 : s0 < n) :
    ∃ p : ℕ → ℕ, p 0 = s0 ∧ (∀ i, p i < n ∧ A.testBit (p i) = true) ∧
      ∀ i, p (i + 1) ∈ M.getD (p i) [] := by
  have step : ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [] := by
    intro u hu hA
    have h1 := hok
    simp only [ok, List.all_eq_true, List.mem_range] at h1
    have h2 := h1 u hu
    simp only [hA, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at h2
    obtain ⟨w, hw, hAw, hm⟩ := h2
    exact ⟨w, hw, hAw, hm.elim (hN u hu w) (hE u w)⟩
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

theorem fin {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (A B : ℕ)
    (hall : (ok n N E A && ok n N E B && dj n A B && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n)) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨⟨⟨⟨⟨hA, hB⟩, hd⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hall
  obtain ⟨p, hp0, hpA, hpM⟩ := walk M N n E A s0 hN hE hA h1 h3
  obtain ⟨q, hq0, hqB, hqM⟩ := walk M N n E B t0 hN hE hB h2 h4
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpM i, hqM i⟩, fun i j hij => ?_⟩
  simp only [dj, List.all_eq_true, List.mem_range] at hd
  have h5 := hd (p i) (hpA i).1
  have h6 := (hpA i).2
  have h7 := (hqB j).2
  rw [hij] at h5 h6
  simp [h6, h7] at h5

end PEqualNP.Outside.L_lib_29462

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29462 : (let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [16, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [7, 8], [9, 10, 17], [9, 10]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 18 → ∀ w ∈ ([[11, 12], [2, 13], [3, 4], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [16, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [7, 8], [9, 10, 17], [9, 10]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
  interval_cases w
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
    interval_cases w
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 25258 232789 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 26667 230228 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 25256 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 26667 230228 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 25256 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 26667 230228 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 25256 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 26667 230228 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 28715 232276 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 29354 232789 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 25256 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 25256 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 26667 230228 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 26667 230228 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 26667 230228 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    exact PEqualNP.Outside.L_lib_29462.fin hN hE 24618 232405 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24622 237441 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 31401 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24620 236881 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 31401 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 26668 234321 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24622 237441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24622 237441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24622 237441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24622 237441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24622 237441 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 31401 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 31401 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24622 237441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24622 237441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24622 237441 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    exact PEqualNP.Outside.L_lib_29462.fin hN hE 16424 34518 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 8254 237441 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 31401 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 25258 232789 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 25260 236881 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 25256 230742 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 26795 230228 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 24746 230228 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 24748 230224 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 24744 231254 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 245639 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 245639 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 4121 257958 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 8218 253861 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 19117 238930 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24 262119 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 152 261991 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 91418 166629 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 536 261543 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 9242 252837 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6168 255910 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 4120 257959 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 253863 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 16408 245671 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6233 255910 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16494 32912 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16492 32912 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16488 32912 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 88 262055 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16488 32912 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 91482 166565 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18030 32912 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 17518 32912 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6233 255910 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 4184 257959 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 32912 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16488 32912 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 91226 166821 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 158829 99088 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 91290 166757 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 156698 35557 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 16440 245703 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 245639 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 245639 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 245639 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 245639 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 245639 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 245639 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 245639 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 262087 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 16398 32944 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 16396 32944 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 16392 32944 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 262087 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 262087 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 262087 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 17934 32944 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 17422 32944 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 262087 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 262087 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24584 32944 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 262087 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 262087 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 262087 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 245639 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 245639 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 245639 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 24744 231254 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229183 32960 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 27819 230228 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 26794 230228 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 28842 230228 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 24744 231254 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 24744 231254 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229183 32960 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 93355 164692 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 158891 99152 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 25256 230742 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 33472 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 33408 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 24632 230336 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 27306 234837 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 29354 232789 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 25256 230742 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 25256 230742 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 56 33408 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 24632 230336 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 24632 230336 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 31401 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 26682 234305 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 8254 237441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 8254 237441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 8254 237441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 8254 237441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 8254 237441 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 31401 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 31401 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 8254 237441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 8254 237441 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 8254 237441 (by decide +kernel)
  · exact (hwne rfl).elim
  · exact (hwK (by decide)).elim
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    exact PEqualNP.Outside.L_lib_29462.fin hN hE 91434 166613 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 91946 35029 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24746 232789 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 229163 32980 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24744 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 229167 32976 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24744 231254 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 229183 32960 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 25770 232277 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 227115 35028 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 225067 37076 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24744 230742 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 24744 231254 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 229183 32960 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 93354 168789 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 158890 103253 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    exact PEqualNP.Outside.L_lib_29462.fin hN hE 25642 232277 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    exact PEqualNP.Outside.L_lib_29462.fin hN hE 26666 234837 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    exact PEqualNP.Outside.L_lib_29462.fin hN hE 28714 232405 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    exact PEqualNP.Outside.L_lib_29462.fin hN hE 24616 34518 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    exact PEqualNP.Outside.L_lib_29462.fin hN hE 16424 34518 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 25258 232789 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 732 261411 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 732 261411 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 732 261411 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 732 261411 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 732 261411 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2780 259363 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4828 257315 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 25256 230742 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 24746 232277 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 261923 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 261923 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 261923 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 28842 232789 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 261923 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 25770 232277 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2268 259875 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 4316 257315 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 29866 232277 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 28842 232789 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 91306 166741 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 156842 101205 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 259362 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 21165 240978 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 259362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 4797 240962 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 18445 239090 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 24586 232277 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16396 240595 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16392 34486 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2141 260002 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 24650 232757 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 16456 34486 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 16488 240515 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 91466 166581 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2653 259490 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 25674 232245 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2140 260003 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4188 257955 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 24648 34486 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 16456 34486 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 84557 173490 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 222538 35509 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 25258 232789 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 732 253219 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 732 253219 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 732 253219 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2269 246560 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 732 253219 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 732 253219 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2269 246560 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2780 251171 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 4828 249123 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 8924 253219 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2269 246560 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2269 246560 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2269 246560 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2269 246560 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 24746 232789 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 253731 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 253731 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 253731 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 4348 232707 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 253731 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 25770 232277 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 2268 251683 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 4316 249123 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 8412 253731 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 20700 232739 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 91306 166741 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 158890 103253 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 19147 230708 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2141 260002 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2077 260066 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 4825 257318 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 4825 257318 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16490 232853 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16490 232725 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2589 259554 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2076 260067 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 4124 258019 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16490 240917 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18973 239010 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16490 232725 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16490 232725 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16490 232725 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 124 262019 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 83308 174723 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2653 259490 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 1116 261027 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2140 260003 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 4188 257955 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2077 260066 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 34454 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 34454 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 34454 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 230806 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 34454 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 34454 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2076 260067 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 4124 258019 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8282 249125 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 9304 252711 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8280 251174 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 253286 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8280 247206 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8280 251174 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8282 248613 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8280 251174 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8280 249126 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8280 251174 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10330 251169 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10330 251169 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10330 251169 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 31433 230710 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10330 251169 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10330 251169 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10330 251169 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10330 251169 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8280 251174 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8280 251174 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8280 251174 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8280 251174 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18973 239042 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 34454 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 230806 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 230806 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 16488 240515 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 84589 173442 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 214380 43651 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 23247 230704 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 230720 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2141 260002 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2143 255904 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 124 262019 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 231735 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 229686 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 229686 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 215403 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 229686 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7903 246048 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 229696 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2075 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 24 34432 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 166549 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 8] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83402 166453 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32822 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32852 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 166533 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 21194 232757 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 21707 230196 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 5339 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7387 246560 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 21707 232244 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 21194 232757 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 8920 247078 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7387 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7387 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7387 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7387 246560 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 20650 232213 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4825 257318 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4825 257318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4825 257318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 250657 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4825 257318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4825 257318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 250657 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4825 257318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 251681 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 13017 249126 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 250657 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 250657 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 250657 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 250657 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16552 236806 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 1240 260903 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 18634 234805 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 20682 232245 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 8408 253222 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16552 236822 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 87402 163968 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 83112 170775 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 87402 163968 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83226 174821 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83226 166629 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 174725 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 730 261413 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3291 258852 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3291 258852 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3291 258852 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2778 259365 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3291 258852 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3291 258852 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3291 258852 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3291 258852 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3291 258852 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3291 258852 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 218 261925 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2268 251169 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2268 251169 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2268 251169 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 15065 247078 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2268 251169 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2268 251169 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2268 251169 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2268 251169 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16552 232197 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 1240 260903 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2266 259365 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 4314 257317 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 8408 253222 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16552 232197 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 177282 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 83080 166693 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 177282 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 166533 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 730 261413 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 22731 230196 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6363 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6363 246560 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2778 259365 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4826 257317 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 8920 247078 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6363 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6363 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6363 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6363 246560 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 218 261925 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84843 173188 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16616 230678 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 17608 232245 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2266 259365 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 4314 257317 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 8408 253222 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16552 230678 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 173186 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 83112 166677 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 173186 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 166533 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 85354 176773 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 174725 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 66938 191109 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 174725 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 148842 109189 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 174725 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32848 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32800 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32832 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83402 166453 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 213450 36405 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83402 166453 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 36948 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 41044 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 2779 49184 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 148938 100917 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83402 166453 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3613 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3613 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2074 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 4122 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 18459 229792 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 166549 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 84509 173474 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 166549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 231734 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 233782 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 237878 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7903 246048 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7903 246048 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2653 259490 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2075 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24 34432 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 17514 232341 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 17514 232213 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2589 259554 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 231765 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 229750 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 8] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83402 166453 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32822 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32852 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 5145 256870 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 5145 256870 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 5145 256998 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 33472 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 5149 256994 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 730 261413 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 734 253217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 33472 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2778 259365 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32848 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32800 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32832 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83402 166453 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 147882 36373 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83402 170549 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 36948 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 41044 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 67034 49184 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 148938 100917 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83402 166453 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 229750 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 5149 256482 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2074 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 4122 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16408 240515 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 17514 232213 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 17514 232213 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 17514 232213 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2140 260003 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 4188 257955 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 14431 247712 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 16488 240515 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 84589 173442 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 150127 99712 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6399 231168 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 21706 232245 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 14559 247584 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 22751 231200 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2141 260002 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2143 255904 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 124 262019 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 173186 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2653 259490 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 85867 32896 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2140 260003 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 4188 257955 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 14431 247712 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18538 231168 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 84589 173442 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 215917 42114 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 83114 166741 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 148650 101205 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 21195 232756 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 19147 234804 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 19147 238900 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 23245 230706 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 251170 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2749 234818 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 2141 260002 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2077 34434 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              interval_cases w
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 19115 230740 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 21161 238934 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 8218 248805 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 4825 257318 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 8218 248805 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 8218 248805 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 8218 248805 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 4825 257318 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 8218 252901 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 19117 230736 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 21163 232788 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 19115 234836 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 34434 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24 34434 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24682 232341 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24682 232213 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2589 259554 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24682 232725 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2076 34434 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 4124 34434 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 34434 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 16408 239010 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24682 232213 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24682 232213 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24682 232213 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 124 262019 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 19147 230708 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 85356 168579 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 23247 230704 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 230720 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 231735 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 229686 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 229686 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 223595 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 229686 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7903 246048 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 229696 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2077 260066 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 24 34432 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 91498 166549 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 8] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 91594 166453 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32822 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32852 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([4, 14] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2061 260066 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 14 34432 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 12 34432 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 682 261461 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 680 261463 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 680 261463 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 744 261399 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 680 261463 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2730 259413 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 170 261973 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6889 255254 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 15017 247126 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 168 261975 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 232261 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 91498 166533 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 168 261975 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 232 261911 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 1192 260951 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2218 259413 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 4266 257365 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 8360 253270 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16520 232277 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84765 177346 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 83080 166741 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84765 177346 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 75082 166581 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 650 261493 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 648 261495 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 680 261463 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 712 261431 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 648 261495 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2698 259445 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 138 262005 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6793 255350 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6793 255350 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6857 255286 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6793 255350 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6793 255350 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6793 255350 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 14985 247158 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 136 262007 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 232261 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 91498 166533 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 168 261975 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 200 261943 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 1160 260983 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2186 259445 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 4234 257397 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 8328 253302 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16520 232309 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84765 177378 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 83080 166773 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84765 177378 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 75082 166581 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 3597 258546 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 3597 258546 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2060 260067 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 4108 258019 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 8200 34432 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 17098 232757 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 23755 230196 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 17096 230710 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 23759 230192 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7359 230208 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 17096 230710 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 20683 232244 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 21194 232757 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 25288 230710 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16586 232757 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 222 253729 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 23241 230710 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 16588 236849 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 222 253729 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3262 234305 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 23241 230710 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 222 253729 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 222 253729 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 222 253729 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 222 253729 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 31433 230710 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 222 253729 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 222 253729 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 222 253729 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 222 253729 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16584 230710 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 230726 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 91498 166533 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16616 230678 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16584 230710 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 17608 232247 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 18634 234805 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 20682 232757 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 24776 230710 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 20682 232245 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 164994 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 91370 166677 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 164994 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 68109 165298 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 206154 35509 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32848 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32800 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 32832 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 91594 166453 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 221642 36405 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 91594 166453 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 36948 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18056 41044 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10971 49184 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 157130 100917 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 91594 166453 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3613 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3613 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2076 260067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 4124 258019 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26651 229792 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 91498 166549 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 84509 165282 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 91498 166549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 231734 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 233782 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18120 237878 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7903 246048 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7903 246048 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6399 231168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 21706 232245 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6367 247584 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 14559 247584 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 22751 231200 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 164994 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 91338 166709 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 164994 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 21195 232756 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 19147 234804 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 19147 238900 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 2653 259490 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 28362 233781 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 19147 229684 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 8] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 91530 166485 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 221576 34903 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 229291 32852 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2077 34434 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1116 261027 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1116 261027 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1116 261027 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1148 260995 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1116 261027 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255904 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3164 258979 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 5212 256931 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255904 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255904 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255904 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255904 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 34434 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 24 34434 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 25706 232341 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 25706 232213 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2589 259554 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 21193 230710 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 17100 236849 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 734 251169 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 17096 232759 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 9242 248677 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 9242 248805 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 9242 248677 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 33472 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 5149 256994 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2076 34434 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 4124 34434 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 34434 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 18973 230818 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 25706 232213 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 25706 232213 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 25706 232213 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 229295 32848 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 229343 32800 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 229311 32832 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 91530 166485 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 221576 35926 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 227243 34900 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 225195 36948 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 221099 41044 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 212959 49184 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 156074 100949 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 93578 168533 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 19147 229684 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2751 229696 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 5213 256418 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 2140 260003 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 4188 257955 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 8284 253859 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 16488 232323 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 84589 165250 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 150125 99714 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 251170 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 2269 251682 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 24746 232789 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 253731 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 253731 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 253731 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 4348 233219 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 253731 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 25770 232277 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 2268 251683 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 4316 249635 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 8412 253731 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 20700 233251 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 91306 166741 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 156842 101205 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 251170 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4829 249122 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 251170 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 251170 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 251170 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 251170 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 251170 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 91402 166613 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 18957 239058 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 25610 35509 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 26634 234357 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 28682 232309 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 24584 34486 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 25258 232789 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 700 253251 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 700 253251 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 700 253251 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 700 253251 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2237 246592 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 700 253251 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2237 246592 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2748 251203 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 4796 249155 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 8892 253251 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2237 246592 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2237 246592 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2237 246592 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2237 246592 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 24746 232789 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 253763 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 253763 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 253763 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 253763 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 4348 249091 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 25770 232277 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 2236 251715 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 4284 249155 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 8380 253763 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 20668 232771 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 91306 166741 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 158890 103253 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 19115 230740 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2141 260002 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2077 260066 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 4793 257350 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 4793 257350 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 262117 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16490 232853 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16490 232725 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2589 259554 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2076 260067 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 4124 258019 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16490 240917 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18973 239010 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16490 232725 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16490 232725 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16490 232725 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 124 262019 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 83308 174723 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2653 259490 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 1116 261027 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2140 260003 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 4188 257955 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2077 260066 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 34454 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 34454 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 262115 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 34454 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 230806 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 34454 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 34454 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2076 260067 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 4124 258019 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8218 249189 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 9240 252775 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8280 251174 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 251206 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 247270 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 251238 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8218 248677 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 251238 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 249190 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 251238 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6905 255238 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10266 251233 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10266 251233 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 31401 230742 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10266 251233 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10266 251233 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10266 251233 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 10266 251233 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 251238 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 251238 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 251238 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 251238 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16408 239042 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 34454 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 230806 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24680 230806 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 16488 240515 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 84589 173442 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 214380 43651 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 23215 230736 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 247104 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2141 260002 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2143 255904 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 124 262019 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 231767 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 229718 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 229718 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 215405 42626 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 229718 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7903 246048 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7871 246080 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2075 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 24 34432 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 166549 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 8] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83370 166485 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 32854 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 32852 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 166533 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 21162 232789 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 21675 230228 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7355 246592 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 21675 232276 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 21162 232789 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 8888 247110 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7355 246592 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7355 246592 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7355 246592 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7355 246592 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 20650 232277 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4793 257350 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4793 257350 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4793 257350 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4793 257350 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4825 257318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4793 257350 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 250689 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4793 257350 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 251713 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 12985 249158 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 250689 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 250689 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 250689 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 250689 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 1208 260935 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 18602 234837 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 20650 232277 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 8376 253254 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16552 236886 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 87402 163968 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 83112 170839 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 87402 163968 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83226 174821 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83226 174821 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 174725 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 698 261445 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3259 258884 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3259 258884 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2746 259397 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3259 258884 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3259 258884 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3259 258884 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3259 258884 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3259 258884 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3259 258884 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 186 261957 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6905 255238 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2236 251201 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2236 251201 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 15033 247110 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2236 251201 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2236 251201 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2236 251201 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2236 251201 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 1208 260935 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2234 259397 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 4282 257349 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 8376 253254 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16552 232261 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 177282 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 83112 166725 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 177282 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 166533 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 698 261445 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 22699 230228 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6331 246592 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2746 259397 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4794 257349 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 8888 247110 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6331 246592 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6331 246592 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6331 246592 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6331 246592 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 186 261957 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84843 173188 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 17576 232277 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2234 259397 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 4282 257349 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 8376 253254 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16552 230742 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 173186 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 83112 166741 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 173186 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 166533 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 85354 176773 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 174725 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 66938 191109 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 174725 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 148842 109189 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 174725 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 32848 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1752 32800 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 32832 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83370 166485 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 147882 36437 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83370 166485 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 36948 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 41044 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 212991 49152 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 147880 100949 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83370 166485 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3613 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3613 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2074 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 4122 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 18459 229856 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 166549 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 84509 173506 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 83306 166549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 231766 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 233814 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 237910 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7871 246080 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7871 246080 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2653 259490 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2075 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 26 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 24 34432 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 17514 232341 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 17514 232213 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2589 259554 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 231765 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 229718 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 8] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83370 166485 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 32854 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 32852 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 5145 256870 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 5145 256870 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 5145 256998 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 33472 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 5149 256994 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 698 261445 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 702 253249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 33472 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2746 259397 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1050 261093 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 32848 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 19165 32800 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 32832 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83370 166485 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 147882 36373 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83370 170581 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 36948 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 41044 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 212991 49152 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 148906 100949 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 83370 166485 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 229718 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 5149 256482 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 258530 (by decide +kernel)
                · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2074 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 4122 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 16408 240515 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 17514 232213 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 17514 232213 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 17514 232213 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2140 260003 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 4188 257955 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 14431 247712 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 16488 240515 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 84589 173442 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 150127 99712 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 247104 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6399 247552 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 21674 232277 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 14527 247616 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 22719 231232 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2141 260002 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2143 255904 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 124 262019 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 173186 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2653 259490 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 69467 32896 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2140 260003 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 4188 257955 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 14431 247712 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18538 231168 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 84589 173442 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 215917 42114 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 83114 166741 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 148650 101205 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 21163 232788 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 19115 234836 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 19115 238932 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 247104 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 247104 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 247104 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 247104 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 23213 230738 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 251170 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2749 251202 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 2141 260002 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2077 34434 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              interval_cases w
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 19115 230740 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 21161 238934 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 8218 248805 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 4793 257350 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6873 255270 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 8218 248805 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 8218 248805 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 4793 257350 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 8218 252901 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 6841 255302 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 262113 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 19117 230736 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 21163 232788 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 19115 234836 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255968 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 34434 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24 34434 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24682 232341 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24682 232213 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2589 259554 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24682 232725 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 2076 34434 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 4124 34434 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 34434 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 16408 239042 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24682 232213 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24682 232213 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 24682 232213 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 92 262051 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 124 262019 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 19115 230740 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 85356 168579 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 23215 230736 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6879 247072 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 247104 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 231767 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 229718 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 229718 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 223597 34434 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 229718 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7903 246048 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7871 246080 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2077 260066 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 24 34432 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 91498 166549 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 8] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 91562 166485 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 32854 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 32852 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([4, 14] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2061 260066 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 14 34432 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 12 34432 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 682 261461 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 680 261463 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 680 261463 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 744 261399 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 680 261463 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2730 259413 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3243 258900 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 170 261973 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6889 255254 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 15017 247126 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2220 251217 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 168 261975 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 91498 166533 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 168 261975 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 232 261911 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 1192 260951 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2218 259413 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 4266 257365 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 8360 253270 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16552 232277 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84765 177346 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 83112 166741 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84765 177346 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 75082 166581 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 650 261493 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 648 261495 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 680 261463 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 712 261431 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 648 261495 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2698 259445 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3211 258932 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 138 262005 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6793 255350 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6793 255350 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6825 255318 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6857 255286 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6793 255350 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6793 255350 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 6793 255350 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 14985 247158 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2188 251249 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 136 262007 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 91498 166533 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 168 261975 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 200 261943 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 1160 260983 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2186 259445 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 4234 257397 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 8328 253302 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16552 232277 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84765 177378 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 83112 166741 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84765 177378 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 75082 166581 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 3597 258546 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 3597 258546 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2060 260067 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 4108 258019 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 8200 34432 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 17066 232789 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 23723 230228 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 17064 230742 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 23727 230224 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7391 246560 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7359 246592 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 17064 230742 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7359 246592 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 20651 232276 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 21162 232789 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 25256 230742 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7359 246592 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7359 246592 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7359 246592 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 7359 246592 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16554 232789 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 190 253761 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 23209 230742 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 16556 236881 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 3294 250657 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 190 253761 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 23209 230742 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 190 253761 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 190 253761 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 190 253761 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 190 253761 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 31401 230742 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 190 253761 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 190 253761 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 190 253761 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 190 253761 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16552 230742 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 216 261927 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 91498 166533 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29462.fin hN hE 184 261959 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16552 230742 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 16616 230678 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 17576 232279 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 18602 234837 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 20650 232789 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 24744 230742 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 20650 232277 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 164994 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 91370 166677 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 164994 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 68109 165330 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 206154 35509 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 32848 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1752 32800 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 32832 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 91562 166485 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 156074 36437 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 91562 166485 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 36948 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 41044 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 212991 49152 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 156072 100949 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 91562 166485 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3613 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 3613 258530 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2076 260067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 4124 258019 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 34432 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 26651 229856 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 91498 166549 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 84509 165314 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 91498 166549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 231766 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 233814 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 18088 237910 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7871 246080 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 7871 246080 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 247104 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6399 247552 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 21674 232277 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 6335 247616 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 14527 247616 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 22719 231232 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 164994 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 91306 166741 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 84845 164994 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 21163 232788 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 19115 234836 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 19115 238932 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 247104 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 247104 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 247104 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 6847 247104 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 2653 259490 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 20138 233813 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 19115 229716 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 8] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 91562 166485 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 221608 34903 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 229291 32852 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2077 34434 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1116 261027 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1116 261027 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1116 261027 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1148 260995 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1116 261027 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255904 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3164 258979 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 5212 256931 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255904 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255904 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 30 34432 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255904 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 2079 255904 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 28 34434 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 24 34434 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 25706 232341 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 25706 232213 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2589 259554 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 21161 230742 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 17068 236881 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 702 251201 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 261089 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 17064 232791 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 728 261415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 9242 248805 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 9242 248677 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29462.fin hN hE 696 261447 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 1054 33472 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 5149 256994 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29462.fin hN hE 3101 259042 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 2076 34434 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 4124 34434 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 8216 34434 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 18973 230818 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 25706 232213 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 25706 232213 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29462.fin hN hE 25706 232213 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 229295 32848 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 229343 32800 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 229311 32832 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 91562 166485 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 221608 35926 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 227243 34900 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 225195 36948 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 221099 41044 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 212991 49152 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 156074 100949 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
                exact PEqualNP.Outside.L_lib_29462.fin hN hE 93610 168533 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 19115 229716 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3774 246080 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 5213 256418 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 98047 164096 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 3165 258466 (by decide +kernel)
            · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 2140 260003 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 4188 257955 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 8284 253859 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 16488 232323 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 84589 165250 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 150125 99714 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2749 251202 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 2237 251714 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 24746 232789 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 253763 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 253763 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 253763 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 188 253763 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 4348 249603 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 25770 232277 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 2236 251715 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 4284 249667 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 8380 253763 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 20668 233283 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
              exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 91306 166741 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
            exact PEqualNP.Outside.L_lib_29462.fin hN hE 156842 101205 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2749 251202 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 4797 249154 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2749 251202 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2749 251202 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2749 251202 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2749 251202 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 2749 251202 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 84493 173522 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 156682 35509 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 259362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2269 259874 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 24746 232277 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 261923 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 261923 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 261923 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 28842 232789 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 220 261923 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 27818 234325 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 2268 259875 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 4316 257827 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 24744 230742 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 28842 232789 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29462.ex ([7, 15] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
          exact PEqualNP.Outside.L_lib_29462.fin hN hE 229247 32896 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 91306 166741 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
        exact PEqualNP.Outside.L_lib_29462.fin hN hE 156842 101205 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 259362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 4829 257314 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 259362 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 259362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 259362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 259362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
      exact PEqualNP.Outside.L_lib_29462.fin hN hE 2781 259362 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    exact PEqualNP.Outside.L_lib_29462.fin hN hE 91434 166613 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29462.consE hwM hE
    exact PEqualNP.Outside.L_lib_29462.fin hN hE 156714 35541 (by decide +kernel)
