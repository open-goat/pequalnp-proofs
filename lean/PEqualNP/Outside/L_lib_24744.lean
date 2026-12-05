import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24744 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (r : Fin n → ℕ),
    (∀ u v, adj u v = adj v u) →
    (∀ u v, adj u v = true → r u ≠ r v) →
    (∀ v x y, x ≠ y → adj v x = true → adj v y = true → r v < r x → r v < r y → adj x y = true) →
    ((∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ¬ ∃ f : Fin (k + 1) → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) := by
  decide +kernel
