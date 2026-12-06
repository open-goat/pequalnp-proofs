import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26159 :
    let N : List (List ℕ) := [[1, 2, 3], [0, 2, 3], [0, 3], [0, 1]]
    (¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
          (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
          (∀ i j : ℕ, p i ≠ q j))) ∧
    (∀ x : ℕ, ((x ≠ 0 ∧ ∃ p : ℕ → ℕ, p 0 = 0 ∧ (∀ i : ℕ, p (i + 1) ∈ N.getD (p i) []) ∧ (∀ i : ℕ, (p i ≠ 2 ∧ p i ≠ x))) ∨
                (x ≠ 2 ∧ ∃ q : ℕ → ℕ, q 0 = 2 ∧ (∀ i : ℕ, q (i + 1) ∈ N.getD (q i) []) ∧ (∀ i : ℕ, (q i ≠ 0 ∧ q i ≠ x))))) := by
  decide +kernel
