import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25014 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (v : Fin n) (c : Fin n → Fin 3),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    (∀ x y, x ≠ v → y ≠ v → adj x y = true → c x ≠ c y) →
    ∀ k : Fin 3, ∃ y, adj v y = true ∧ c y = k := by
  decide +kernel
