import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_lib_30751 : (let N : List (List ℕ) := [[3, 4], [23, 24], [0, 31], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 2, 22], [1, 2], [2, 24, 25], [0, 25, 26], [2, 26, 27], [0, 27, 28], [2, 28, 29], [0, 29, 30], [0, 2, 30], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 23 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M hMlen hM
  have hNval : N = ([[3, 4], [23, 24], [0, 31], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 2, 22], [1, 2], [2, 24, 25], [0, 25, 26], [2, 26, 27], [0, 27, 28], [2, 28, 29], [0, 29, 30], [0, 2, 30], [0, 2], [0, 1]] : List (List ℕ)) := rfl
  have h30 := hM 30 (by omega)
  have h0 : (0:ℕ) ∈ M.getD 30 [] := h30.1 0 (by simp [hNval])
  have h2 : (2:ℕ) ∈ M.getD 30 [] := h30.1 2 (by simp [hNval])
  have hcard : 3 ≤ (M.getD 30 []).toFinset.card := h30.2.2
  obtain ⟨e, hefin, hne⟩ : ∃ e, e ∈ (M.getD 30 []).toFinset ∧ e ∉ ({0, 2} : Finset ℕ) := by
    by_contra hc
    push_neg at hc
    have hc2 : (M.getD 30 []).toFinset.card ≤ 2 :=
      le_trans (Finset.card_le_card hc) (by simp)
    omega
  have heM : e ∈ M.getD 30 [] := by simpa using hefin
  have heLt : e < 32 := (h30.2.1 e heM).1
  have heNe : e ≠ 30 := (h30.2.1 e heM).2
  have hne0 : e ≠ 0 := by intro hh; exact hne (by simp [hh])
  have hne2 : e ≠ 2 := by intro hh; exact hne (by simp [hh])
  have hNsub : ∀ (v w : ℕ), v < 32 → w ∈ N.getD v [] → w ∈ M.getD v [] :=
    fun v w hv hw => (hM v hv).1 w hw
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 14 ∨ e = 15 ∨ e = 16 ∨ e = 17 ∨ e = 18 ∨ e = 19 ∨ e = 20 ∨ e = 21 ∨ e = 22 ∨ e = 23 ∨ e = 24 ∨ e = 25 ∨ e = 26 ∨ e = 27 ∨ e = 28 ∨ e = 29 ∨ e = 30 ∨ e = 31) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd h hne0
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 1] : List ℕ).getD (j % 6) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 6 = 5 ∨ i % 6 = 4 ∨ i % 6 = 3 ∨ i % 6 = 2 ∨ i % 6 = 1 ∨ i % 6 = 0) with hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 6 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 6 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 6 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 6 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 6 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 6 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 1] : List ℕ).getD (j % 6) 0 ∈ [1, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 6 = 5 ∨ j % 6 = 4 ∨ j % 6 = 3 ∨ j % 6 = 2 ∨ j % 6 = 1 ∨ j % 6 = 0) with hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · exact absurd h hne2
  · subst h
    refine ⟨fun i => ([12, 2, 0, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 3) 0,
      fun j => ([23, 25, 27, 29, 30, 3, 1] : List ℕ).getD (j % 7) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 3 = 2 ∨ (i - 1) % 3 = 1 ∨ (i - 1) % 3 = 0) with hm | hm | hm
          · have hn : i % 3 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 3 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 4 (by omega) (by simp [hNval])
          · have hn : i % 3 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 7 = 6 ∨ i % 7 = 5 ∨ i % 7 = 4 ∨ i % 7 = 3 ∨ i % 7 = 2 ∨ i % 7 = 1 ∨ i % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 7 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 6 := by omega
          simp [hi, hn]
          exact hNsub 3 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 7 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 3) 0 ∈ [0, 2, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 3 = 2 ∨ (i - 1) % 3 = 1 ∨ (i - 1) % 3 = 0) with hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 3, 1] : List ℕ).getD (j % 7) 0 ∈ [1, 3, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 7 = 6 ∨ j % 7 = 5 ∨ j % 7 = 4 ∨ j % 7 = 3 ∨ j % 7 = 2 ∨ j % 7 = 1 ∨ j % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 4, 12] : List ℕ) → x ∈ ([1, 3, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 14, 16, 18, 20, 22, 1, 24, 25, 26, 28, 30, 4, 6, 8, 10] : List ℕ).getD (i % 16) 0,
      fun j => ([23, 2, 0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21] : List ℕ).getD (if j < 1 then j else 1 + (j - 1) % 12) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i % 16 = 15 ∨ i % 16 = 14 ∨ i % 16 = 13 ∨ i % 16 = 12 ∨ i % 16 = 11 ∨ i % 16 = 10 ∨ i % 16 = 9 ∨ i % 16 = 8 ∨ i % 16 = 7 ∨ i % 16 = 6 ∨ i % 16 = 5 ∨ i % 16 = 4 ∨ i % 16 = 3 ∨ i % 16 = 2 ∨ i % 16 = 1 ∨ i % 16 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 16 = 0 := by omega
          simp [hi, hn]
          exact hNsub 10 12 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 15 := by omega
          simp [hi, hn]
          exact hNsub 8 10 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 14 := by omega
          simp [hi, hn]
          exact hNsub 6 8 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 13 := by omega
          simp [hi, hn]
          exact hNsub 4 6 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 12 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 16 = 11 := by omega
          simp [hi, hn]
          exact hNsub 28 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 10 := by omega
          simp [hi, hn]
          exact hNsub 26 28 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 9 := by omega
          simp [hi, hn]
          exact hNsub 25 26 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 8 := by omega
          simp [hi, hn]
          exact hNsub 24 25 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 7 := by omega
          simp [hi, hn]
          exact hNsub 1 24 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 6 := by omega
          simp [hi, hn]
          exact hNsub 22 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 5 := by omega
          simp [hi, hn]
          exact hNsub 20 22 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 4 := by omega
          simp [hi, hn]
          exact hNsub 18 20 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 3 := by omega
          simp [hi, hn]
          exact hNsub 16 18 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 2 := by omega
          simp [hi, hn]
          exact hNsub 14 16 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 16 = 1 := by omega
          simp [hi, hn]
          exact hNsub 12 14 (by omega) (by simp [hNval])
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 23 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 12 = 11 ∨ (i - 1) % 12 = 10 ∨ (i - 1) % 12 = 9 ∨ (i - 1) % 12 = 8 ∨ (i - 1) % 12 = 7 ∨ (i - 1) % 12 = 6 ∨ (i - 1) % 12 = 5 ∨ (i - 1) % 12 = 4 ∨ (i - 1) % 12 = 3 ∨ (i - 1) % 12 = 2 ∨ (i - 1) % 12 = 1 ∨ (i - 1) % 12 = 0) with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
          · have hn : i % 12 = 0 := by omega
            simp [hm, hn]
            exact hNsub 21 2 (by omega) (by simp [hNval])
          · have hn : i % 12 = 11 := by omega
            simp [hm, hn]
            exact hNsub 19 21 (by omega) (by simp [hNval])
          · have hn : i % 12 = 10 := by omega
            simp [hm, hn]
            exact hNsub 17 19 (by omega) (by simp [hNval])
          · have hn : i % 12 = 9 := by omega
            simp [hm, hn]
            exact hNsub 15 17 (by omega) (by simp [hNval])
          · have hn : i % 12 = 8 := by omega
            simp [hm, hn]
            exact hNsub 13 15 (by omega) (by simp [hNval])
          · have hn : i % 12 = 7 := by omega
            simp [hm, hn]
            exact hNsub 11 13 (by omega) (by simp [hNval])
          · have hn : i % 12 = 6 := by omega
            simp [hm, hn]
            exact hNsub 9 11 (by omega) (by simp [hNval])
          · have hn : i % 12 = 5 := by omega
            simp [hm, hn]
            exact hNsub 7 9 (by omega) (by simp [hNval])
          · have hn : i % 12 = 4 := by omega
            simp [hm, hn]
            exact hNsub 5 7 (by omega) (by simp [hNval])
          · have hn : i % 12 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 5 (by omega) (by simp [hNval])
          · have hn : i % 12 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 12 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 14, 16, 18, 20, 22, 1, 24, 25, 26, 28, 30, 4, 6, 8, 10] : List ℕ).getD (i % 16) 0 ∈ [1, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25, 26, 28, 30] := by
        intro i
        rcases (by omega : i % 16 = 15 ∨ i % 16 = 14 ∨ i % 16 = 13 ∨ i % 16 = 12 ∨ i % 16 = 11 ∨ i % 16 = 10 ∨ i % 16 = 9 ∨ i % 16 = 8 ∨ i % 16 = 7 ∨ i % 16 = 6 ∨ i % 16 = 5 ∨ i % 16 = 4 ∨ i % 16 = 3 ∨ i % 16 = 2 ∨ i % 16 = 1 ∨ i % 16 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hq : ∀ j, ([23, 2, 0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21] : List ℕ).getD (if j < 1 then j else 1 + (j - 1) % 12) 0 ∈ [0, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23] := by
        intro j
        rcases (by omega : j = 0 ∨ j ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ j < 1)]
          rcases (by omega : (j - 1) % 12 = 11 ∨ (j - 1) % 12 = 10 ∨ (j - 1) % 12 = 9 ∨ (j - 1) % 12 = 8 ∨ (j - 1) % 12 = 7 ∨ (j - 1) % 12 = 6 ∨ (j - 1) % 12 = 5 ∨ (j - 1) % 12 = 4 ∨ (j - 1) % 12 = 3 ∨ (j - 1) % 12 = 2 ∨ (j - 1) % 12 = 1 ∨ (j - 1) % 12 = 0) with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hd : ∀ x, x ∈ ([1, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25, 26, 28, 30] : List ℕ) → x ∈ ([0, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 5, 1] : List ℕ).getD (j % 7) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 7 = 6 ∨ i % 7 = 5 ∨ i % 7 = 4 ∨ i % 7 = 3 ∨ i % 7 = 2 ∨ i % 7 = 1 ∨ i % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 7 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 6 := by omega
          simp [hi, hn]
          exact hNsub 5 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 7 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 5, 1] : List ℕ).getD (j % 7) 0 ∈ [1, 5, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 7 = 6 ∨ j % 7 = 5 ∨ j % 7 = 4 ∨ j % 7 = 3 ∨ j % 7 = 2 ∨ j % 7 = 1 ∨ j % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 5, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 3) 0,
      fun j => ([23, 24, 25, 26, 27, 28, 29, 30, 6, 7, 1] : List ℕ).getD (j % 11) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 3 = 2 ∨ (i - 1) % 3 = 1 ∨ (i - 1) % 3 = 0) with hm | hm | hm
          · have hn : i % 3 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 3 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 4 (by omega) (by simp [hNval])
          · have hn : i % 3 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 11 = 10 ∨ i % 11 = 9 ∨ i % 11 = 8 ∨ i % 11 = 7 ∨ i % 11 = 6 ∨ i % 11 = 5 ∨ i % 11 = 4 ∨ i % 11 = 3 ∨ i % 11 = 2 ∨ i % 11 = 1 ∨ i % 11 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 11 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 10 := by omega
          simp [hi, hn]
          exact hNsub 7 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 9 := by omega
          simp [hi, hn]
          exact hNsub 6 7 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 8 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 11 = 7 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 6 := by omega
          simp [hi, hn]
          exact hNsub 28 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 5 := by omega
          simp [hi, hn]
          exact hNsub 27 28 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 4 := by omega
          simp [hi, hn]
          exact hNsub 26 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 3 := by omega
          simp [hi, hn]
          exact hNsub 25 26 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 2 := by omega
          simp [hi, hn]
          exact hNsub 24 25 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 24 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 3) 0 ∈ [0, 2, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 3 = 2 ∨ (i - 1) % 3 = 1 ∨ (i - 1) % 3 = 0) with hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 24, 25, 26, 27, 28, 29, 30, 6, 7, 1] : List ℕ).getD (j % 11) 0 ∈ [1, 6, 7, 23, 24, 25, 26, 27, 28, 29, 30] := by
        intro j
        rcases (by omega : j % 11 = 10 ∨ j % 11 = 9 ∨ j % 11 = 8 ∨ j % 11 = 7 ∨ j % 11 = 6 ∨ j % 11 = 5 ∨ j % 11 = 4 ∨ j % 11 = 3 ∨ j % 11 = 2 ∨ j % 11 = 1 ∨ j % 11 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 4, 12] : List ℕ) → x ∈ ([1, 6, 7, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 7, 1] : List ℕ).getD (j % 7) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 7 = 6 ∨ i % 7 = 5 ∨ i % 7 = 4 ∨ i % 7 = 3 ∨ i % 7 = 2 ∨ i % 7 = 1 ∨ i % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 7 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 6 := by omega
          simp [hi, hn]
          exact hNsub 7 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 7 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 7, 1] : List ℕ).getD (j % 7) 0 ∈ [1, 7, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 7 = 6 ∨ j % 7 = 5 ∨ j % 7 = 4 ∨ j % 7 = 3 ∨ j % 7 = 2 ∨ j % 7 = 1 ∨ j % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 7, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 3) 0,
      fun j => ([23, 24, 25, 26, 27, 28, 29, 30, 8, 9, 1] : List ℕ).getD (j % 11) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 3 = 2 ∨ (i - 1) % 3 = 1 ∨ (i - 1) % 3 = 0) with hm | hm | hm
          · have hn : i % 3 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 3 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 4 (by omega) (by simp [hNval])
          · have hn : i % 3 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 11 = 10 ∨ i % 11 = 9 ∨ i % 11 = 8 ∨ i % 11 = 7 ∨ i % 11 = 6 ∨ i % 11 = 5 ∨ i % 11 = 4 ∨ i % 11 = 3 ∨ i % 11 = 2 ∨ i % 11 = 1 ∨ i % 11 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 11 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 10 := by omega
          simp [hi, hn]
          exact hNsub 9 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 9 := by omega
          simp [hi, hn]
          exact hNsub 8 9 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 8 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 11 = 7 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 6 := by omega
          simp [hi, hn]
          exact hNsub 28 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 5 := by omega
          simp [hi, hn]
          exact hNsub 27 28 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 4 := by omega
          simp [hi, hn]
          exact hNsub 26 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 3 := by omega
          simp [hi, hn]
          exact hNsub 25 26 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 2 := by omega
          simp [hi, hn]
          exact hNsub 24 25 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 24 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 3) 0 ∈ [0, 2, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 3 = 2 ∨ (i - 1) % 3 = 1 ∨ (i - 1) % 3 = 0) with hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 24, 25, 26, 27, 28, 29, 30, 8, 9, 1] : List ℕ).getD (j % 11) 0 ∈ [1, 8, 9, 23, 24, 25, 26, 27, 28, 29, 30] := by
        intro j
        rcases (by omega : j % 11 = 10 ∨ j % 11 = 9 ∨ j % 11 = 8 ∨ j % 11 = 7 ∨ j % 11 = 6 ∨ j % 11 = 5 ∨ j % 11 = 4 ∨ j % 11 = 3 ∨ j % 11 = 2 ∨ j % 11 = 1 ∨ j % 11 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 4, 12] : List ℕ) → x ∈ ([1, 8, 9, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 9, 1] : List ℕ).getD (j % 7) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 7 = 6 ∨ i % 7 = 5 ∨ i % 7 = 4 ∨ i % 7 = 3 ∨ i % 7 = 2 ∨ i % 7 = 1 ∨ i % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 7 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 6 := by omega
          simp [hi, hn]
          exact hNsub 9 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 7 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 9, 1] : List ℕ).getD (j % 7) 0 ∈ [1, 9, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 7 = 6 ∨ j % 7 = 5 ∨ j % 7 = 4 ∨ j % 7 = 3 ∨ j % 7 = 2 ∨ j % 7 = 1 ∨ j % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 9, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 3) 0,
      fun j => ([23, 24, 25, 26, 27, 28, 29, 30, 10, 11, 1] : List ℕ).getD (j % 11) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 3 = 2 ∨ (i - 1) % 3 = 1 ∨ (i - 1) % 3 = 0) with hm | hm | hm
          · have hn : i % 3 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 3 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 4 (by omega) (by simp [hNval])
          · have hn : i % 3 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 11 = 10 ∨ i % 11 = 9 ∨ i % 11 = 8 ∨ i % 11 = 7 ∨ i % 11 = 6 ∨ i % 11 = 5 ∨ i % 11 = 4 ∨ i % 11 = 3 ∨ i % 11 = 2 ∨ i % 11 = 1 ∨ i % 11 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 11 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 10 := by omega
          simp [hi, hn]
          exact hNsub 11 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 9 := by omega
          simp [hi, hn]
          exact hNsub 10 11 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 8 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 11 = 7 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 6 := by omega
          simp [hi, hn]
          exact hNsub 28 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 5 := by omega
          simp [hi, hn]
          exact hNsub 27 28 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 4 := by omega
          simp [hi, hn]
          exact hNsub 26 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 3 := by omega
          simp [hi, hn]
          exact hNsub 25 26 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 2 := by omega
          simp [hi, hn]
          exact hNsub 24 25 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 24 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 3) 0 ∈ [0, 2, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 3 = 2 ∨ (i - 1) % 3 = 1 ∨ (i - 1) % 3 = 0) with hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 24, 25, 26, 27, 28, 29, 30, 10, 11, 1] : List ℕ).getD (j % 11) 0 ∈ [1, 10, 11, 23, 24, 25, 26, 27, 28, 29, 30] := by
        intro j
        rcases (by omega : j % 11 = 10 ∨ j % 11 = 9 ∨ j % 11 = 8 ∨ j % 11 = 7 ∨ j % 11 = 6 ∨ j % 11 = 5 ∨ j % 11 = 4 ∨ j % 11 = 3 ∨ j % 11 = 2 ∨ j % 11 = 1 ∨ j % 11 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 4, 12] : List ℕ) → x ∈ ([1, 10, 11, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 11, 1] : List ℕ).getD (j % 7) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 7 = 6 ∨ i % 7 = 5 ∨ i % 7 = 4 ∨ i % 7 = 3 ∨ i % 7 = 2 ∨ i % 7 = 1 ∨ i % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 7 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 6 := by omega
          simp [hi, hn]
          exact hNsub 11 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 7 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 11, 1] : List ℕ).getD (j % 7) 0 ∈ [1, 11, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 7 = 6 ∨ j % 7 = 5 ∨ j % 7 = 4 ∨ j % 7 = 3 ∨ j % 7 = 2 ∨ j % 7 = 1 ∨ j % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 11, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 14, 16, 18, 20, 22, 1, 24, 25, 27, 28, 29, 30] : List ℕ).getD (i % 13) 0,
      fun j => ([23, 2, 0, 4] : List ℕ).getD (if j < 1 then j else 1 + (j - 1) % 3) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i % 13 = 12 ∨ i % 13 = 11 ∨ i % 13 = 10 ∨ i % 13 = 9 ∨ i % 13 = 8 ∨ i % 13 = 7 ∨ i % 13 = 6 ∨ i % 13 = 5 ∨ i % 13 = 4 ∨ i % 13 = 3 ∨ i % 13 = 2 ∨ i % 13 = 1 ∨ i % 13 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 13 = 0 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 13 = 12 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 13 = 11 := by omega
          simp [hi, hn]
          exact hNsub 28 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 13 = 10 := by omega
          simp [hi, hn]
          exact hNsub 27 28 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 13 = 9 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 13 = 8 := by omega
          simp [hi, hn]
          exact hNsub 24 25 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 13 = 7 := by omega
          simp [hi, hn]
          exact hNsub 1 24 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 13 = 6 := by omega
          simp [hi, hn]
          exact hNsub 22 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 13 = 5 := by omega
          simp [hi, hn]
          exact hNsub 20 22 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 13 = 4 := by omega
          simp [hi, hn]
          exact hNsub 18 20 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 13 = 3 := by omega
          simp [hi, hn]
          exact hNsub 16 18 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 13 = 2 := by omega
          simp [hi, hn]
          exact hNsub 14 16 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 13 = 1 := by omega
          simp [hi, hn]
          exact hNsub 12 14 (by omega) (by simp [hNval])
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 23 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 3 = 2 ∨ (i - 1) % 3 = 1 ∨ (i - 1) % 3 = 0) with hm | hm | hm
          · have hn : i % 3 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 3 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 4 (by omega) (by simp [hNval])
          · have hn : i % 3 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 14, 16, 18, 20, 22, 1, 24, 25, 27, 28, 29, 30] : List ℕ).getD (i % 13) 0 ∈ [1, 12, 14, 16, 18, 20, 22, 24, 25, 27, 28, 29, 30] := by
        intro i
        rcases (by omega : i % 13 = 12 ∨ i % 13 = 11 ∨ i % 13 = 10 ∨ i % 13 = 9 ∨ i % 13 = 8 ∨ i % 13 = 7 ∨ i % 13 = 6 ∨ i % 13 = 5 ∨ i % 13 = 4 ∨ i % 13 = 3 ∨ i % 13 = 2 ∨ i % 13 = 1 ∨ i % 13 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hq : ∀ j, ([23, 2, 0, 4] : List ℕ).getD (if j < 1 then j else 1 + (j - 1) % 3) 0 ∈ [0, 2, 4, 23] := by
        intro j
        rcases (by omega : j = 0 ∨ j ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ j < 1)]
          rcases (by omega : (j - 1) % 3 = 2 ∨ (j - 1) % 3 = 1 ∨ (j - 1) % 3 = 0) with hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hd : ∀ x, x ∈ ([1, 12, 14, 16, 18, 20, 22, 24, 25, 27, 28, 29, 30] : List ℕ) → x ∈ ([0, 2, 4, 23] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 13, 1] : List ℕ).getD (j % 7) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 7 = 6 ∨ i % 7 = 5 ∨ i % 7 = 4 ∨ i % 7 = 3 ∨ i % 7 = 2 ∨ i % 7 = 1 ∨ i % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 7 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 6 := by omega
          simp [hi, hn]
          exact hNsub 13 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 7 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 13, 1] : List ℕ).getD (j % 7) 0 ∈ [1, 13, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 7 = 6 ∨ j % 7 = 5 ∨ j % 7 = 4 ∨ j % 7 = 3 ∨ j % 7 = 2 ∨ j % 7 = 1 ∨ j % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 13, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 14, 16, 18, 20, 22, 1] : List ℕ).getD (j % 11) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 11 = 10 ∨ i % 11 = 9 ∨ i % 11 = 8 ∨ i % 11 = 7 ∨ i % 11 = 6 ∨ i % 11 = 5 ∨ i % 11 = 4 ∨ i % 11 = 3 ∨ i % 11 = 2 ∨ i % 11 = 1 ∨ i % 11 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 11 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 10 := by omega
          simp [hi, hn]
          exact hNsub 22 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 9 := by omega
          simp [hi, hn]
          exact hNsub 20 22 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 8 := by omega
          simp [hi, hn]
          exact hNsub 18 20 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 7 := by omega
          simp [hi, hn]
          exact hNsub 16 18 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 6 := by omega
          simp [hi, hn]
          exact hNsub 14 16 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 11 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 11 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 14, 16, 18, 20, 22, 1] : List ℕ).getD (j % 11) 0 ∈ [1, 14, 16, 18, 20, 22, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 11 = 10 ∨ j % 11 = 9 ∨ j % 11 = 8 ∨ j % 11 = 7 ∨ j % 11 = 6 ∨ j % 11 = 5 ∨ j % 11 = 4 ∨ j % 11 = 3 ∨ j % 11 = 2 ∨ j % 11 = 1 ∨ j % 11 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 14, 16, 18, 20, 22, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 15, 1] : List ℕ).getD (j % 7) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 7 = 6 ∨ i % 7 = 5 ∨ i % 7 = 4 ∨ i % 7 = 3 ∨ i % 7 = 2 ∨ i % 7 = 1 ∨ i % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 7 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 6 := by omega
          simp [hi, hn]
          exact hNsub 15 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 7 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 15, 1] : List ℕ).getD (j % 7) 0 ∈ [1, 15, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 7 = 6 ∨ j % 7 = 5 ∨ j % 7 = 4 ∨ j % 7 = 3 ∨ j % 7 = 2 ∨ j % 7 = 1 ∨ j % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 15, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 16, 18, 20, 22, 1] : List ℕ).getD (j % 10) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 10 = 9 ∨ i % 10 = 8 ∨ i % 10 = 7 ∨ i % 10 = 6 ∨ i % 10 = 5 ∨ i % 10 = 4 ∨ i % 10 = 3 ∨ i % 10 = 2 ∨ i % 10 = 1 ∨ i % 10 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 10 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 10 = 9 := by omega
          simp [hi, hn]
          exact hNsub 22 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 10 = 8 := by omega
          simp [hi, hn]
          exact hNsub 20 22 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 10 = 7 := by omega
          simp [hi, hn]
          exact hNsub 18 20 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 10 = 6 := by omega
          simp [hi, hn]
          exact hNsub 16 18 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 10 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 10 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 10 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 10 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 10 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 16, 18, 20, 22, 1] : List ℕ).getD (j % 10) 0 ∈ [1, 16, 18, 20, 22, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 10 = 9 ∨ j % 10 = 8 ∨ j % 10 = 7 ∨ j % 10 = 6 ∨ j % 10 = 5 ∨ j % 10 = 4 ∨ j % 10 = 3 ∨ j % 10 = 2 ∨ j % 10 = 1 ∨ j % 10 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 16, 18, 20, 22, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 17, 1] : List ℕ).getD (j % 7) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 7 = 6 ∨ i % 7 = 5 ∨ i % 7 = 4 ∨ i % 7 = 3 ∨ i % 7 = 2 ∨ i % 7 = 1 ∨ i % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 7 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 6 := by omega
          simp [hi, hn]
          exact hNsub 17 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 7 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 17, 1] : List ℕ).getD (j % 7) 0 ∈ [1, 17, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 7 = 6 ∨ j % 7 = 5 ∨ j % 7 = 4 ∨ j % 7 = 3 ∨ j % 7 = 2 ∨ j % 7 = 1 ∨ j % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 17, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 18, 20, 22, 1] : List ℕ).getD (j % 9) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 9 = 8 ∨ i % 9 = 7 ∨ i % 9 = 6 ∨ i % 9 = 5 ∨ i % 9 = 4 ∨ i % 9 = 3 ∨ i % 9 = 2 ∨ i % 9 = 1 ∨ i % 9 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 9 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 9 = 8 := by omega
          simp [hi, hn]
          exact hNsub 22 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 9 = 7 := by omega
          simp [hi, hn]
          exact hNsub 20 22 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 9 = 6 := by omega
          simp [hi, hn]
          exact hNsub 18 20 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 9 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 9 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 9 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 9 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 9 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 18, 20, 22, 1] : List ℕ).getD (j % 9) 0 ∈ [1, 18, 20, 22, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 9 = 8 ∨ j % 9 = 7 ∨ j % 9 = 6 ∨ j % 9 = 5 ∨ j % 9 = 4 ∨ j % 9 = 3 ∨ j % 9 = 2 ∨ j % 9 = 1 ∨ j % 9 = 0) with hi | hi | hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 18, 20, 22, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 19, 1] : List ℕ).getD (j % 7) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 7 = 6 ∨ i % 7 = 5 ∨ i % 7 = 4 ∨ i % 7 = 3 ∨ i % 7 = 2 ∨ i % 7 = 1 ∨ i % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 7 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 6 := by omega
          simp [hi, hn]
          exact hNsub 19 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 7 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 19, 1] : List ℕ).getD (j % 7) 0 ∈ [1, 19, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 7 = 6 ∨ j % 7 = 5 ∨ j % 7 = 4 ∨ j % 7 = 3 ∨ j % 7 = 2 ∨ j % 7 = 1 ∨ j % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 19, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 20, 22, 1] : List ℕ).getD (j % 8) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 8 = 7 ∨ i % 8 = 6 ∨ i % 8 = 5 ∨ i % 8 = 4 ∨ i % 8 = 3 ∨ i % 8 = 2 ∨ i % 8 = 1 ∨ i % 8 = 0) with hi | hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 8 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 8 = 7 := by omega
          simp [hi, hn]
          exact hNsub 22 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 8 = 6 := by omega
          simp [hi, hn]
          exact hNsub 20 22 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 8 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 8 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 8 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 8 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 8 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 20, 22, 1] : List ℕ).getD (j % 8) 0 ∈ [1, 20, 22, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 8 = 7 ∨ j % 8 = 6 ∨ j % 8 = 5 ∨ j % 8 = 4 ∨ j % 8 = 3 ∨ j % 8 = 2 ∨ j % 8 = 1 ∨ j % 8 = 0) with hi | hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 20, 22, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 21, 1] : List ℕ).getD (j % 7) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 7 = 6 ∨ i % 7 = 5 ∨ i % 7 = 4 ∨ i % 7 = 3 ∨ i % 7 = 2 ∨ i % 7 = 1 ∨ i % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 7 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 6 := by omega
          simp [hi, hn]
          exact hNsub 21 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 7 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 21, 1] : List ℕ).getD (j % 7) 0 ∈ [1, 21, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 7 = 6 ∨ j % 7 = 5 ∨ j % 7 = 4 ∨ j % 7 = 3 ∨ j % 7 = 2 ∨ j % 7 = 1 ∨ j % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 21, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 22, 1] : List ℕ).getD (j % 7) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 7 = 6 ∨ i % 7 = 5 ∨ i % 7 = 4 ∨ i % 7 = 3 ∨ i % 7 = 2 ∨ i % 7 = 1 ∨ i % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 7 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 6 := by omega
          simp [hi, hn]
          exact hNsub 22 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 7 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 22, 1] : List ℕ).getD (j % 7) 0 ∈ [1, 22, 23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 7 = 6 ∨ j % 7 = 5 ∨ j % 7 = 4 ∨ j % 7 = 3 ∨ j % 7 = 2 ∨ j % 7 = 1 ∨ j % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 22, 23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 1, 24] : List ℕ).getD (if i < 2 then i else 2 + (i - 2) % 4) 0,
      fun j => ([23, 25, 27, 29, 30] : List ℕ).getD (j % 5) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
          exact hNsub 2 0 (by omega) (by simp [hNval])
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 2), if_neg (by omega : ¬ (i + 1 < 2))]
          rcases (by omega : (i - 2) % 4 = 3 ∨ (i - 2) % 4 = 2 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 0) with hm | hm | hm | hm
          · have hn : (i - 1) % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 24 0 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 1 24 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 3 1 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
      · rcases (by omega : i % 5 = 4 ∨ i % 5 = 3 ∨ i % 5 = 2 ∨ i % 5 = 1 ∨ i % 5 = 0) with hi | hi | hi | hi | hi
        · have hn : (i + 1) % 5 = 0 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 5 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 5 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 5 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 5 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 1, 24] : List ℕ).getD (if i < 2 then i else 2 + (i - 2) % 4) 0 ∈ [0, 1, 2, 3, 12, 24] := by
        intro i
        rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 2)]
          rcases (by omega : (i - 2) % 4 = 3 ∨ (i - 2) % 4 = 2 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30] : List ℕ).getD (j % 5) 0 ∈ [23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j % 5 = 4 ∨ j % 5 = 3 ∨ j % 5 = 2 ∨ j % 5 = 1 ∨ j % 5 = 0) with hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 1, 2, 3, 12, 24] : List ℕ) → x ∈ ([23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 24, 26, 28, 30] : List ℕ).getD (if j < 1 then j else 1 + (j - 1) % 4) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 23 24 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact heM
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 28 30 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 26 28 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 24 26 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 24, 26, 28, 30] : List ℕ).getD (if j < 1 then j else 1 + (j - 1) % 4) 0 ∈ [23, 24, 26, 28, 30] := by
        intro j
        rcases (by omega : j = 0 ∨ j ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ j < 1)]
          rcases (by omega : (j - 1) % 4 = 3 ∨ (j - 1) % 4 = 2 ∨ (j - 1) % 4 = 1 ∨ (j - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([23, 24, 26, 28, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 1, 24] : List ℕ).getD (if i < 2 then i else 2 + (i - 2) % 4) 0,
      fun j => ([23, 25, 27, 29, 30] : List ℕ).getD (if j < 1 then j else 1 + (j - 1) % 4) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
          exact hNsub 2 0 (by omega) (by simp [hNval])
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 2), if_neg (by omega : ¬ (i + 1 < 2))]
          rcases (by omega : (i - 2) % 4 = 3 ∨ (i - 2) % 4 = 2 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 0) with hm | hm | hm | hm
          · have hn : (i - 1) % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 24 0 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 1 24 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 3 1 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 23 25 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact heM
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 29 30 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 27 29 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 25 27 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 1, 24] : List ℕ).getD (if i < 2 then i else 2 + (i - 2) % 4) 0 ∈ [0, 1, 2, 3, 12, 24] := by
        intro i
        rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 2)]
          rcases (by omega : (i - 2) % 4 = 3 ∨ (i - 2) % 4 = 2 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30] : List ℕ).getD (if j < 1 then j else 1 + (j - 1) % 4) 0 ∈ [23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j = 0 ∨ j ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ j < 1)]
          rcases (by omega : (j - 1) % 4 = 3 ∨ (j - 1) % 4 = 2 ∨ (j - 1) % 4 = 1 ∨ (j - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hd : ∀ x, x ∈ ([0, 1, 2, 3, 12, 24] : List ℕ) → x ∈ ([23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 1, 24] : List ℕ).getD (if i < 2 then i else 2 + (i - 2) % 4) 0,
      fun j => ([23, 25, 26, 28, 30] : List ℕ).getD (if j < 2 then j else 2 + (j - 2) % 3) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
          exact hNsub 2 0 (by omega) (by simp [hNval])
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 2), if_neg (by omega : ¬ (i + 1 < 2))]
          rcases (by omega : (i - 2) % 4 = 3 ∨ (i - 2) % 4 = 2 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 0) with hm | hm | hm | hm
          · have hn : (i - 1) % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 24 0 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 1 24 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 3 1 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
      · rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
          exact hNsub 25 26 (by omega) (by simp [hNval])
        · simp [hi]
          exact hNsub 23 25 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 2), if_neg (by omega : ¬ (i + 1 < 2))]
          rcases (by omega : (i - 2) % 3 = 2 ∨ (i - 2) % 3 = 1 ∨ (i - 2) % 3 = 0) with hm | hm | hm
          · have hn : (i - 1) % 3 = 0 := by omega
            simp [hm, hn]
            exact heM
          · have hn : (i - 1) % 3 = 2 := by omega
            simp [hm, hn]
            exact hNsub 28 30 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 3 = 1 := by omega
            simp [hm, hn]
            exact hNsub 26 28 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 1, 24] : List ℕ).getD (if i < 2 then i else 2 + (i - 2) % 4) 0 ∈ [0, 1, 2, 3, 12, 24] := by
        intro i
        rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 2)]
          rcases (by omega : (i - 2) % 4 = 3 ∨ (i - 2) % 4 = 2 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 26, 28, 30] : List ℕ).getD (if j < 2 then j else 2 + (j - 2) % 3) 0 ∈ [23, 25, 26, 28, 30] := by
        intro j
        rcases (by omega : j = 1 ∨ j = 0 ∨ j ≥ 2) with hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp only [if_neg (by omega : ¬ j < 2)]
          rcases (by omega : (j - 2) % 3 = 2 ∨ (j - 2) % 3 = 1 ∨ (j - 2) % 3 = 0) with hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hd : ∀ x, x ∈ ([0, 1, 2, 3, 12, 24] : List ℕ) → x ∈ ([23, 25, 26, 28, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 1, 24] : List ℕ).getD (if i < 2 then i else 2 + (i - 2) % 4) 0,
      fun j => ([23, 25, 27, 29, 30] : List ℕ).getD (if j < 2 then j else 2 + (j - 2) % 3) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
          exact hNsub 2 0 (by omega) (by simp [hNval])
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 2), if_neg (by omega : ¬ (i + 1 < 2))]
          rcases (by omega : (i - 2) % 4 = 3 ∨ (i - 2) % 4 = 2 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 0) with hm | hm | hm | hm
          · have hn : (i - 1) % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 24 0 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 1 24 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 3 1 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
      · rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · simp [hi]
          exact hNsub 23 25 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 2), if_neg (by omega : ¬ (i + 1 < 2))]
          rcases (by omega : (i - 2) % 3 = 2 ∨ (i - 2) % 3 = 1 ∨ (i - 2) % 3 = 0) with hm | hm | hm
          · have hn : (i - 1) % 3 = 0 := by omega
            simp [hm, hn]
            exact heM
          · have hn : (i - 1) % 3 = 2 := by omega
            simp [hm, hn]
            exact hNsub 29 30 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 3 = 1 := by omega
            simp [hm, hn]
            exact hNsub 27 29 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 1, 24] : List ℕ).getD (if i < 2 then i else 2 + (i - 2) % 4) 0 ∈ [0, 1, 2, 3, 12, 24] := by
        intro i
        rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 2)]
          rcases (by omega : (i - 2) % 4 = 3 ∨ (i - 2) % 4 = 2 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30] : List ℕ).getD (if j < 2 then j else 2 + (j - 2) % 3) 0 ∈ [23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j = 1 ∨ j = 0 ∨ j ≥ 2) with hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp only [if_neg (by omega : ¬ j < 2)]
          rcases (by omega : (j - 2) % 3 = 2 ∨ (j - 2) % 3 = 1 ∨ (j - 2) % 3 = 0) with hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hd : ∀ x, x ∈ ([0, 1, 2, 3, 12, 24] : List ℕ) → x ∈ ([23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 1, 24] : List ℕ).getD (if i < 2 then i else 2 + (i - 2) % 4) 0,
      fun j => ([23, 25, 27, 28, 30] : List ℕ).getD (if j < 3 then j else 3 + (j - 3) % 2) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
          exact hNsub 2 0 (by omega) (by simp [hNval])
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 2), if_neg (by omega : ¬ (i + 1 < 2))]
          rcases (by omega : (i - 2) % 4 = 3 ∨ (i - 2) % 4 = 2 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 0) with hm | hm | hm | hm
          · have hn : (i - 1) % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 24 0 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 1 24 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 3 1 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
      · rcases (by omega : i = 2 ∨ i = 1 ∨ i = 0 ∨ i ≥ 3) with hi | hi | hi | hi
        · simp [hi]
          exact hNsub 27 28 (by omega) (by simp [hNval])
        · simp [hi]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · simp [hi]
          exact hNsub 23 25 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 3), if_neg (by omega : ¬ (i + 1 < 3))]
          rcases (by omega : (i - 3) % 2 = 1 ∨ (i - 3) % 2 = 0) with hm | hm
          · have hn : (i - 2) % 2 = 0 := by omega
            simp [hm, hn]
            exact heM
          · have hn : (i - 2) % 2 = 1 := by omega
            simp [hm, hn]
            exact hNsub 28 30 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 1, 24] : List ℕ).getD (if i < 2 then i else 2 + (i - 2) % 4) 0 ∈ [0, 1, 2, 3, 12, 24] := by
        intro i
        rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 2)]
          rcases (by omega : (i - 2) % 4 = 3 ∨ (i - 2) % 4 = 2 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 28, 30] : List ℕ).getD (if j < 3 then j else 3 + (j - 3) % 2) 0 ∈ [23, 25, 27, 28, 30] := by
        intro j
        rcases (by omega : j = 2 ∨ j = 1 ∨ j = 0 ∨ j ≥ 3) with hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp only [if_neg (by omega : ¬ j < 3)]
          rcases (by omega : (j - 3) % 2 = 1 ∨ (j - 3) % 2 = 0) with hm | hm
          · simp [hm]
          · simp [hm]
      have hd : ∀ x, x ∈ ([0, 1, 2, 3, 12, 24] : List ℕ) → x ∈ ([23, 25, 27, 28, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 1, 24] : List ℕ).getD (if i < 2 then i else 2 + (i - 2) % 4) 0,
      fun j => ([23, 25, 27, 29, 30] : List ℕ).getD (if j < 3 then j else 3 + (j - 3) % 2) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
          exact hNsub 2 0 (by omega) (by simp [hNval])
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 2), if_neg (by omega : ¬ (i + 1 < 2))]
          rcases (by omega : (i - 2) % 4 = 3 ∨ (i - 2) % 4 = 2 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 0) with hm | hm | hm | hm
          · have hn : (i - 1) % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 24 0 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 1 24 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 3 1 (by omega) (by simp [hNval])
          · have hn : (i - 1) % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
      · rcases (by omega : i = 2 ∨ i = 1 ∨ i = 0 ∨ i ≥ 3) with hi | hi | hi | hi
        · simp [hi]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · simp [hi]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · simp [hi]
          exact hNsub 23 25 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 3), if_neg (by omega : ¬ (i + 1 < 3))]
          rcases (by omega : (i - 3) % 2 = 1 ∨ (i - 3) % 2 = 0) with hm | hm
          · have hn : (i - 2) % 2 = 0 := by omega
            simp [hm, hn]
            exact heM
          · have hn : (i - 2) % 2 = 1 := by omega
            simp [hm, hn]
            exact hNsub 29 30 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 1, 24] : List ℕ).getD (if i < 2 then i else 2 + (i - 2) % 4) 0 ∈ [0, 1, 2, 3, 12, 24] := by
        intro i
        rcases (by omega : i = 1 ∨ i = 0 ∨ i ≥ 2) with hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 2)]
          rcases (by omega : (i - 2) % 4 = 3 ∨ (i - 2) % 4 = 2 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30] : List ℕ).getD (if j < 3 then j else 3 + (j - 3) % 2) 0 ∈ [23, 25, 27, 29, 30] := by
        intro j
        rcases (by omega : j = 2 ∨ j = 1 ∨ j = 0 ∨ j ≥ 3) with hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp only [if_neg (by omega : ¬ j < 3)]
          rcases (by omega : (j - 3) % 2 = 1 ∨ (j - 3) % 2 = 0) with hm | hm
          · simp [hm]
          · simp [hm]
      have hd : ∀ x, x ∈ ([0, 1, 2, 3, 12, 24] : List ℕ) → x ∈ ([23, 25, 27, 29, 30] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
  · exact absurd h heNe
  · subst h
    refine ⟨fun i => ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0,
      fun j => ([23, 25, 27, 29, 30, 31, 1] : List ℕ).getD (j % 7) 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      constructor
      · rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
          exact hNsub 12 2 (by omega) (by simp [hNval])
        · simp only [if_neg (by omega : ¬ i < 1), if_neg (by omega : ¬ (i + 1 < 1))]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · have hn : i % 4 = 0 := by omega
            simp [hm, hn]
            exact hNsub 4 2 (by omega) (by simp [hNval])
          · have hn : i % 4 = 3 := by omega
            simp [hm, hn]
            exact hNsub 3 4 (by omega) (by simp [hNval])
          · have hn : i % 4 = 2 := by omega
            simp [hm, hn]
            exact hNsub 0 3 (by omega) (by simp [hNval])
          · have hn : i % 4 = 1 := by omega
            simp [hm, hn]
            exact hNsub 2 0 (by omega) (by simp [hNval])
      · rcases (by omega : i % 7 = 6 ∨ i % 7 = 5 ∨ i % 7 = 4 ∨ i % 7 = 3 ∨ i % 7 = 2 ∨ i % 7 = 1 ∨ i % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · have hn : (i + 1) % 7 = 0 := by omega
          simp [hi, hn]
          exact hNsub 1 23 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 6 := by omega
          simp [hi, hn]
          exact hNsub 31 1 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 5 := by omega
          simp [hi, hn]
          exact heM
        · have hn : (i + 1) % 7 = 4 := by omega
          simp [hi, hn]
          exact hNsub 29 30 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 3 := by omega
          simp [hi, hn]
          exact hNsub 27 29 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 2 := by omega
          simp [hi, hn]
          exact hNsub 25 27 (by omega) (by simp [hNval])
        · have hn : (i + 1) % 7 = 1 := by omega
          simp [hi, hn]
          exact hNsub 23 25 (by omega) (by simp [hNval])
    · intro i j
      have hp : ∀ i, ([12, 2, 0, 3, 4] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 4) 0 ∈ [0, 2, 3, 4, 12] := by
        intro i
        rcases (by omega : i = 0 ∨ i ≥ 1) with hi | hi
        · simp [hi]
        · simp only [if_neg (by omega : ¬ i < 1)]
          rcases (by omega : (i - 1) % 4 = 3 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 0) with hm | hm | hm | hm
          · simp [hm]
          · simp [hm]
          · simp [hm]
          · simp [hm]
      have hq : ∀ j, ([23, 25, 27, 29, 30, 31, 1] : List ℕ).getD (j % 7) 0 ∈ [1, 23, 25, 27, 29, 30, 31] := by
        intro j
        rcases (by omega : j % 7 = 6 ∨ j % 7 = 5 ∨ j % 7 = 4 ∨ j % 7 = 3 ∨ j % 7 = 2 ∨ j % 7 = 1 ∨ j % 7 = 0) with hi | hi | hi | hi | hi | hi | hi
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
        · simp [hi]
      have hd : ∀ x, x ∈ ([0, 2, 3, 4, 12] : List ℕ) → x ∈ ([1, 23, 25, 27, 29, 30, 31] : List ℕ) → False := by
        intro x hx hx2
        simp at hx hx2
        omega
      intro hje
      simp only [] at hje
      exact hd _ (hp i) (by rw [hje]; exact hq j)
