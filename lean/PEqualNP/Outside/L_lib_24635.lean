import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24635 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    ∃ adj' : Fin n → Fin n → Bool,
      (∀ u v, adj' u v = adj' v u) ∧ (∀ u v, adj' u v = true → adj u v = true) ∧
      (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj' u v = true → c u ≠ c v) ∧
      (∀ a b, adj' a b = true → ∃ c : Fin n → Fin 3,
         ∀ u v, adj' u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) := by
  decide +kernel
