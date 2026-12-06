import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_30844 : (let N : List (List ℕ) := [[1, 8], [3, 10], [1, 3], [4, 5], [5, 12], [6, 13], [0, 7], [0, 14], [1, 9], [2, 3], [3, 4], [5, 6], [5, 11], [6, 7], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M hlen hM
  have arc : ∀ v w : ℕ, v < 15 →
      w ∈ ([[1, 8], [3, 10], [1, 3], [4, 5], [5, 12], [6, 13], [0, 7], [0, 14], [1, 9], [2, 3], [3, 4], [5, 6], [5, 11], [6, 7], [0, 1]] : List (List ℕ)).getD v [] → w ∈ M.getD v [] :=
    fun v w hv hw => (hM v hv).1 w hw
  have ex : ∀ v a b : ℕ, v < 15 → ∃ w : ℕ, w ∈ M.getD v [] ∧ ¬ (w = a ∨ w = b) := by
    intro v a b hv
    by_contra hcon
    have hsub : (M.getD v []).toFinset ⊆ ({a, b} : Finset ℕ) := by
      intro x hx
      rw [List.mem_toFinset] at hx
      by_contra hx2
      exact hcon ⟨x, hx, by simpa using hx2⟩
    have h1 := Finset.card_le_card hsub
    have h2 : ({a, b} : Finset ℕ).card ≤ 2 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      simp
    have h3 := (hM v hv).2.2
    omega
  have key : ∀ (S T : List ℕ) (g h : ℕ → ℕ), 2 ∈ S → 12 ∈ T →
      (∀ a ∈ S, ∀ b ∈ T, a ≠ b) →
      (∀ v ∈ S, g v ∈ M.getD v [] ∧ g v ∈ S) →
      (∀ v ∈ T, h v ∈ M.getD v [] ∧ h v ∈ T) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro S T g h h2 h12 hd hg hh
    have hs : ∀ k : ℕ, g^[k] 2 ∈ S := by
      intro k
      induction k with
      | zero => simpa using h2
      | succ k ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).2
    have ht : ∀ k : ℕ, h^[k] 12 ∈ T := by
      intro k
      induction k with
      | zero => simpa using h12
      | succ k ih => rw [Function.iterate_succ_apply']; exact (hh _ ih).2
    refine ⟨fun i => g^[i] 2, fun i => h^[i] 12, by simp, by simp, ?_, ?_⟩
    · intro i
      refine ⟨?_, ?_⟩
      · show g^[i + 1] 2 ∈ M.getD (g^[i] 2) []
        rw [Function.iterate_succ_apply']
        exact (hg _ (hs i)).1
      · show h^[i + 1] 12 ∈ M.getD (h^[i] 12) []
        rw [Function.iterate_succ_apply']
        exact (hh _ (ht i)).1
    · intro i j
      exact hd _ (hs i) _ (ht j)
  obtain ⟨w3, hw3, hn3⟩ := ex 3 4 5 (by norm_num)
  obtain ⟨hl3, hd3⟩ := (hM 3 (by norm_num)).2.1 w3 hw3
  interval_cases w3
  ·
    refine key [2, 3, 0, 8, 9] [12, 5, 6, 7, 14, 1, 10, 4] (fun v => ([8, 0, 3, 0, 0, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
        (fun v => ([0, 10, 0, 0, 5, 6, 7, 14, 0, 0, 4, 0, 5, 0, 1] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨hw3, by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
  ·
    obtain ⟨w14, hw14, hn14⟩ := ex 14 0 1 (by norm_num)
    obtain ⟨hl14, hd14⟩ := (hM 14 (by norm_num)).2.1 w14 hw14
    interval_cases w14
    · simp at hn14
    · simp at hn14
    ·
      refine key [2, 3, 5, 13, 7, 14] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 14, 0, 0, 0, 0, 0, 7, 2] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw14, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5, 13, 7, 14] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 14, 0, 0, 0, 0, 0, 7, 3] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw14, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3] [12, 5, 6, 7, 14, 4] (fun v => ([0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 5, 6, 7, 14, 0, 0, 0, 0, 5, 0, 4] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw14, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3] [12, 5, 6, 7, 14] (fun v => ([0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 6, 7, 14, 0, 0, 0, 0, 5, 0, 5] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw14, by decide⟩
    ·
      refine key [2, 1, 3] [12, 5, 6, 7, 14] (fun v => ([0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 6, 7, 14, 0, 0, 0, 0, 5, 0, 6] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw14, by decide⟩
    ·
      refine key [2, 1, 3] [12, 5, 6, 7, 14] (fun v => ([0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 6, 7, 14, 0, 0, 0, 0, 5, 0, 7] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw14, by decide⟩
    ·
      refine key [2, 3, 5, 13, 7, 14, 8, 9] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 14, 9, 2, 0, 0, 0, 7, 8] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw14, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5, 13, 7, 14, 9] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 14, 0, 2, 0, 0, 0, 7, 9] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw14, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3] [12, 5, 6, 7, 14, 10, 4] (fun v => ([0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 5, 6, 7, 14, 0, 0, 4, 0, 5, 0, 10] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw14, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3] [12, 5, 6, 7, 14, 11] (fun v => ([0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 6, 7, 14, 0, 0, 0, 5, 5, 0, 11] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw14, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3] [12, 5, 6, 7, 14] (fun v => ([0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 6, 7, 14, 0, 0, 0, 0, 5, 0, 12] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw14, by decide⟩
    ·
      refine key [2, 1, 3] [12, 5, 6, 7, 14, 13] (fun v => ([0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 6, 7, 14, 0, 0, 0, 0, 5, 6, 13] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw14, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    · exact absurd rfl hd14
  ·
    refine key [2, 3] [12, 5, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
        (fun v => ([1, 10, 0, 0, 5, 6, 0, 0, 0, 0, 4, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨hw3, by decide⟩
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
  · exact absurd rfl hd3
  · simp at hn3
  · simp at hn3
  ·
    refine key [2, 3, 6, 0, 8, 9] [12, 5, 13, 7, 14, 1, 10, 4] (fun v => ([8, 0, 3, 6, 0, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
        (fun v => ([0, 10, 0, 0, 5, 13, 0, 14, 0, 0, 4, 0, 5, 7, 1] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨hw3, by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
  ·
    obtain ⟨w13, hw13, hn13⟩ := ex 13 6 7 (by norm_num)
    obtain ⟨hl13, hd13⟩ := (hM 13 (by norm_num)).2.1 w13 hw13
    interval_cases w13
    ·
      refine key [2, 3, 5, 13, 0, 8, 9] [12, 11, 6, 7, 14, 1, 10, 4] (fun v => ([8, 0, 3, 5, 0, 13, 0, 0, 9, 2, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 10, 0, 0, 12, 0, 7, 14, 0, 0, 4, 6, 11, 0, 1] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw13, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 7, 0, 8, 9] [12, 5, 13, 1, 10, 4] (fun v => ([8, 0, 3, 7, 0, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 10, 0, 0, 5, 13, 0, 0, 0, 0, 4, 0, 5, 1, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw13, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5, 13] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 0, 0, 0, 0, 0, 0, 2, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw13, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5, 13] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 0, 0, 0, 0, 0, 0, 3, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw13, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3, 7, 0] [12, 5, 13, 4] (fun v => ([1, 3, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 5, 4, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw13, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3, 7, 0] [12, 5, 13] (fun v => ([1, 3, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 5, 5, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw13, by decide⟩
    · simp at hn13
    · simp at hn13
    ·
      refine key [2, 3, 5, 13, 8, 9] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 0, 9, 2, 0, 0, 0, 8, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw13, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5, 13, 9] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 0, 0, 2, 0, 0, 0, 9, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw13, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3, 7, 0] [12, 5, 13, 10, 4] (fun v => ([1, 3, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 4, 0, 5, 10, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw13, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3, 7, 0] [12, 5, 13, 11] (fun v => ([1, 3, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 5, 11, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw13, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3, 7, 0] [12, 5, 13] (fun v => ([1, 3, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 5, 12, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw13, by decide⟩
    · exact absurd rfl hd13
    ·
      refine key [2, 3, 7, 0, 8, 9] [12, 5, 13, 14, 1, 10, 4] (fun v => ([8, 0, 3, 7, 0, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 10, 0, 0, 5, 13, 0, 0, 0, 0, 4, 0, 5, 14, 1] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw13, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
  ·
    refine key [2, 3, 8, 9] [12, 5, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 8, 0, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
        (fun v => ([1, 10, 0, 0, 5, 6, 0, 0, 0, 0, 4, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨hw3, by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
  ·
    refine key [2, 3, 9] [12, 5, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 9, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
        (fun v => ([1, 10, 0, 0, 5, 6, 0, 0, 0, 0, 4, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨hw3, by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
  ·
    obtain ⟨w1, hw1, hn1⟩ := ex 1 3 10 (by norm_num)
    obtain ⟨hl1, hd1⟩ := (hM 1 (by norm_num)).2.1 w1 hw1
    interval_cases w1
    ·
      refine key [2, 3, 10] [12, 5, 6, 0, 1] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw1, by decide⟩
    · exact absurd rfl hd1
    ·
      refine key [2, 1] [12, 5, 6, 0, 8, 9, 3, 4] (fun v => ([0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([8, 0, 0, 4, 5, 6, 0, 0, 9, 3, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw1, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    · simp at hn1
    ·
      refine key [2, 3, 10] [12, 5, 6, 0, 1, 4] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 4, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw1, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 10] [12, 5, 6, 0, 1] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 5, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw1, by decide⟩
    ·
      refine key [2, 3, 10] [12, 5, 6, 0, 1] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 6, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw1, by decide⟩
    ·
      refine key [2, 3, 10] [12, 5, 6, 0, 1, 7] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 7, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw1, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 10] [12, 5, 6, 0, 1, 8] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 8, 0, 0, 0, 6, 0, 0, 1, 0, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw1, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      obtain ⟨w9, hw9, hn9⟩ := ex 9 2 3 (by norm_num)
      obtain ⟨hl9, hd9⟩ := (hM 9 (by norm_num)).2.1 w9 hw9
      interval_cases w9
      ·
        refine key [2, 3, 10] [12, 5, 6, 0, 1, 9] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
            (fun v => ([1, 9, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw3, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw1, by decide⟩
          · exact ⟨hw9, by decide⟩
      ·
        refine key [2, 3, 10] [12, 5, 6, 0, 1, 9] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
            (fun v => ([1, 9, 0, 0, 0, 6, 0, 0, 0, 1, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw3, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw1, by decide⟩
          · exact ⟨hw9, by decide⟩
      · simp at hn9
      · simp at hn9
      ·
        refine key [2, 3, 10] [12, 5, 6, 0, 1, 9, 4] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
            (fun v => ([1, 9, 0, 0, 5, 6, 0, 0, 0, 4, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw3, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw1, by decide⟩
          · exact ⟨hw9, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      ·
        refine key [2, 3, 10] [12, 5, 6, 0, 1, 9] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
            (fun v => ([1, 9, 0, 0, 0, 6, 0, 0, 0, 5, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw3, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw1, by decide⟩
          · exact ⟨hw9, by decide⟩
      ·
        refine key [2, 3, 10] [12, 5, 6, 0, 1, 9] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
            (fun v => ([1, 9, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw3, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw1, by decide⟩
          · exact ⟨hw9, by decide⟩
      ·
        refine key [2, 3, 10] [12, 5, 6, 0, 1, 9, 7] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
            (fun v => ([1, 9, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw3, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw1, by decide⟩
          · exact ⟨hw9, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      ·
        refine key [2, 3, 10] [12, 5, 6, 0, 1, 9, 8] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
            (fun v => ([1, 9, 0, 0, 0, 6, 0, 0, 1, 8, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw3, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw1, by decide⟩
          · exact ⟨hw9, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact absurd rfl hd9
      ·
        refine key [2, 1, 3, 5, 13, 7, 14] [12, 11, 6, 0, 8, 9, 10, 4] (fun v => ([0, 3, 1, 5, 0, 13, 0, 14, 0, 0, 0, 0, 0, 7, 1] : List ℕ).getD v 0)
            (fun v => ([8, 0, 0, 0, 12, 0, 0, 0, 9, 10, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw9, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      ·
        refine key [2, 3, 10] [12, 5, 6, 0, 1, 9, 11] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
            (fun v => ([1, 9, 0, 0, 0, 6, 0, 0, 0, 11, 0, 5, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw3, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw1, by decide⟩
          · exact ⟨hw9, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      ·
        refine key [2, 3, 10] [12, 5, 6, 0, 1, 9] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
            (fun v => ([1, 9, 0, 0, 0, 6, 0, 0, 0, 12, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw3, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw1, by decide⟩
          · exact ⟨hw9, by decide⟩
      ·
        refine key [2, 3, 10] [12, 5, 6, 0, 1, 9, 13] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
            (fun v => ([1, 9, 0, 0, 0, 6, 0, 0, 0, 13, 0, 0, 5, 6, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw3, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw1, by decide⟩
          · exact ⟨hw9, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      ·
        refine key [2, 3, 10] [12, 5, 6, 0, 1, 9, 14] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
            (fun v => ([1, 9, 0, 0, 0, 6, 0, 0, 0, 14, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw3, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · intro v hv
          fin_cases hv
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
          · exact ⟨hw1, by decide⟩
          · exact ⟨hw9, by decide⟩
          · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    · simp at hn1
    ·
      refine key [2, 3, 10] [12, 5, 6, 0, 1, 11] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 11, 0, 0, 0, 6, 0, 0, 0, 0, 0, 5, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw1, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 10] [12, 5, 6, 0, 1] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 12, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw1, by decide⟩
    ·
      refine key [2, 3, 10] [12, 5, 6, 0, 1, 13] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 13, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 5, 6, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw1, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 10] [12, 5, 6, 0, 1, 14] (fun v => ([0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 14, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw1, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
  ·
    refine key [2, 3, 11, 6, 0, 8, 9] [12, 5, 13, 7, 14, 1, 10, 4] (fun v => ([8, 0, 3, 11, 0, 0, 0, 0, 9, 2, 0, 6, 0, 0, 0] : List ℕ).getD v 0)
        (fun v => ([0, 10, 0, 0, 5, 13, 0, 14, 0, 0, 4, 0, 5, 7, 1] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨hw3, by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
  ·
    refine key [2, 1, 10, 4, 5, 13, 7, 14] [12, 11, 6, 0, 8, 9, 3] (fun v => ([0, 10, 1, 0, 5, 13, 0, 14, 0, 0, 4, 0, 0, 7, 1] : List ℕ).getD v 0)
        (fun v => ([8, 0, 0, 12, 0, 0, 0, 0, 9, 3, 0, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    · intro v hv
      fin_cases hv
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · exact ⟨hw3, by decide⟩
  ·
    obtain ⟨w5, hw5, hn5⟩ := ex 5 6 13 (by norm_num)
    obtain ⟨hl5, hd5⟩ := (hM 5 (by norm_num)).2.1 w5 hw5
    interval_cases w5
    ·
      refine key [2, 3, 5, 0, 8, 9] [12, 11, 6, 7, 14, 1, 10, 4] (fun v => ([8, 0, 3, 5, 0, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([0, 10, 0, 0, 12, 0, 7, 14, 0, 0, 4, 6, 11, 0, 1] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw5, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 10, 4, 5] [12, 11, 6, 0, 8, 9, 3, 13] (fun v => ([0, 10, 1, 0, 5, 1, 0, 0, 0, 0, 4, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([8, 0, 0, 13, 0, 0, 0, 0, 9, 3, 0, 6, 11, 6, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw5, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw5, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw5, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 10, 4, 5] [12, 11, 6, 0, 8, 9, 3, 13] (fun v => ([0, 10, 1, 0, 5, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([8, 0, 0, 13, 0, 0, 0, 0, 9, 3, 0, 6, 11, 6, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw5, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    · exact absurd rfl hd5
    · simp at hn5
    ·
      refine key [2, 3, 13, 6, 0, 8, 9] [12, 5, 7, 14, 1, 10, 4] (fun v => ([8, 0, 3, 13, 0, 0, 0, 0, 9, 2, 0, 0, 0, 6, 0] : List ℕ).getD v 0)
          (fun v => ([0, 10, 0, 0, 5, 7, 0, 14, 0, 0, 4, 0, 5, 0, 1] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw5, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5, 8, 9] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 8, 0, 0, 9, 2, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw5, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5, 9] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw5, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 10, 4, 5] [12, 11, 6, 0, 8, 9, 3, 13] (fun v => ([0, 10, 1, 0, 5, 10, 0, 0, 0, 0, 4, 0, 0, 0, 0] : List ℕ).getD v 0)
          (fun v => ([8, 0, 0, 13, 0, 0, 0, 0, 9, 3, 0, 6, 11, 6, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw5, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3, 13, 6, 0] [12, 5, 11] (fun v => ([1, 3, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw5, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3, 13, 6, 0] [12, 5] (fun v => ([1, 3, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw5, by decide⟩
    · simp at hn5
    ·
      refine key [2, 3, 13, 6, 0, 8, 9] [12, 5, 14, 1, 10, 4] (fun v => ([8, 0, 3, 13, 0, 0, 0, 0, 9, 2, 0, 0, 0, 6, 0] : List ℕ).getD v 0)
          (fun v => ([0, 10, 0, 0, 5, 14, 0, 0, 0, 0, 4, 0, 5, 0, 1] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw5, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
  ·
    obtain ⟨w7, hw7, hn7⟩ := ex 7 0 14 (by norm_num)
    obtain ⟨hl7, hd7⟩ := (hM 7 (by norm_num)).2.1 w7 hw7
    interval_cases w7
    · simp at hn7
    ·
      refine key [2, 1, 10, 4, 5, 13, 7] [12, 11, 6, 0, 8, 9, 3, 14] (fun v => ([0, 10, 1, 0, 5, 13, 0, 1, 0, 0, 4, 0, 0, 7, 0] : List ℕ).getD v 0)
          (fun v => ([8, 0, 0, 14, 0, 0, 0, 0, 9, 3, 0, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw7, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5, 13, 7] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 2, 0, 0, 0, 0, 0, 7, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw7, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5, 13, 7] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 3, 0, 0, 0, 0, 0, 7, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw7, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 10, 4, 5, 13, 7] [12, 11, 6, 0, 8, 9, 3, 14] (fun v => ([0, 10, 1, 0, 5, 13, 0, 4, 0, 0, 4, 0, 0, 7, 0] : List ℕ).getD v 0)
          (fun v => ([8, 0, 0, 14, 0, 0, 0, 0, 9, 3, 0, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw7, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5, 13, 7] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 5, 0, 0, 0, 0, 0, 7, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw7, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3, 14] [12, 5, 6, 7] (fun v => ([0, 3, 1, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 6, 7, 6, 0, 0, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw7, by decide⟩
    · exact absurd rfl hd7
    ·
      refine key [2, 3, 5, 13, 7, 8, 9] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 8, 9, 2, 0, 0, 0, 7, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw7, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 3, 5, 13, 7, 9] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 9, 0, 2, 0, 0, 0, 7, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw7, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 10, 4, 5, 13, 7] [12, 11, 6, 0, 8, 9, 3, 14] (fun v => ([0, 10, 1, 0, 5, 13, 0, 10, 0, 0, 4, 0, 0, 7, 0] : List ℕ).getD v 0)
          (fun v => ([8, 0, 0, 14, 0, 0, 0, 0, 9, 3, 0, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw7, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3, 14] [12, 5, 6, 7, 11] (fun v => ([0, 3, 1, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 6, 7, 11, 0, 0, 0, 5, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw7, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    ·
      refine key [2, 1, 3, 14] [12, 5, 6, 7] (fun v => ([0, 3, 1, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List ℕ).getD v 0)
          (fun v => ([0, 0, 0, 0, 0, 6, 7, 12, 0, 0, 0, 0, 5, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw3, by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw7, by decide⟩
    ·
      refine key [2, 3, 5, 13, 7] [12, 11, 6, 0, 1, 10, 4] (fun v => ([0, 0, 3, 5, 0, 13, 0, 13, 0, 0, 0, 0, 0, 7, 0] : List ℕ).getD v 0)
          (fun v => ([1, 10, 0, 0, 12, 0, 0, 0, 0, 0, 4, 6, 11, 0, 0] : List ℕ).getD v 0) (by decide) (by decide) (by decide) ?_ ?_
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨hw7, by decide⟩
      · intro v hv
        fin_cases hv
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
        · exact ⟨arc _ _ (by norm_num) (by decide), by decide⟩
    · simp at hn7
