import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26162 :
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let F : List (List ℕ) := [[0, 5], [2, 5, 9], [4, 7], [6, 5], [8, 11], [10, 8, 5]]
    let G : List (List ℕ) := [[0, 5], [2, 5, 9], [4, 7], [6, 5], [8, 11], [10, 9, 5]]
    (∃ A : ℕ → Bool, ∀ c : ℕ, c < 6 → naeL F A c) ∧
    (∀ A : ℕ → Bool, (∀ c : ℕ, c < 6 → naeL F A c) → A 0 = A 1) ∧
    (∃ A : ℕ → Bool, (∀ c : ℕ, c < 6 → naeL G A c) ∧ A 0 ≠ A 1) := by
  decide +kernel
