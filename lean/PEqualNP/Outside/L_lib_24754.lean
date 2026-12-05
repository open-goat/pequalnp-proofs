import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24754 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool), 0 < n →
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ x y z, adj x y = false → adj y z = false → adj x z = false) →
    ((∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ∃ r : Fin k → Fin n, ∀ v, ∃ i, adj v (r i) = false) := by
  decide +kernel
