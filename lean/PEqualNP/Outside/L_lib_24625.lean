import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24625 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (r : Fin 3 → Fin n),
    (∀ u v, adj u v = adj v u) →
    (∀ x y z, adj x y = false → adj y z = false → adj x z = false) →
    (∀ v, ∃ i, adj v (r i) = false) →
    ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v := by
  decide +kernel
