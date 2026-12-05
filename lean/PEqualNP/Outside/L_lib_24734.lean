import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24734 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ x y z, adj x y = false → adj y z = false → adj x z = false) →
    ((∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ¬ ∃ f : Fin (k + 1) → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) := by
  decide +kernel
