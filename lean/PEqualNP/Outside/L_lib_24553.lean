import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24553 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (f : Fin (k + 1) → Fin n),
    (∀ i j : Fin (k + 1), i ≠ j → adj (f i) (f j) = true) →
    ¬ ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v := by
  decide +kernel
