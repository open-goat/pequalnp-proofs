import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24624 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), 0 < n →
    (∀ u v, adj u v = adj v u) →
    (¬ ∃ f : Fin 4 → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) →
    ∃ r : Fin 3 → Fin n, ∀ v, ∃ i, adj v (r i) = false := by
  decide +kernel
