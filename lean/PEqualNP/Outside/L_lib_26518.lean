import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26518 : (
  let N : List (List ℕ) := [[2, 3], [3, 4], [3, 4], [4, 5], [5, 6], [1, 6], [0, 1]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  refine ⟨fun i => 2 * (i % 4), fun i => 1 + 2 * (i % 3), rfl, rfl, ?_, ?_⟩
  · intro i
    dsimp only
    constructor
    · have hp : ∀ r : Fin 4, 2 * ((r.1 + 1) % 4) ∈ ([[2, 3], [3, 4], [3, 4], [4, 5], [5, 6], [1, 6], [0, 1]] : List (List ℕ)).getD (2 * r.1) [] := by decide
      have hmod : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
      rw [hmod]
      exact hp ⟨i % 4, Nat.mod_lt i (by decide)⟩
    · have hq : ∀ r : Fin 3, 1 + 2 * ((r.1 + 1) % 3) ∈ ([[2, 3], [3, 4], [3, 4], [4, 5], [5, 6], [1, 6], [0, 1]] : List (List ℕ)).getD (1 + 2 * r.1) [] := by decide
      have hmod : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
      rw [hmod]
      exact hq ⟨i % 3, Nat.mod_lt i (by decide)⟩
  · intro i j
    dsimp only
    omega
