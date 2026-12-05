import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24959 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) →
    (¬ ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) →
    ¬ ∃ (c : Fin n → Fin (k + 1)) (s : Fin n → Fin (k + 1)) (w : Fin (k + 1)),
      (∀ u v, adj u v = true → c u ≠ c v) ∧
      (∀ u v, adj u v = true → s u ≠ c v) ∧
      (∀ u, s u ≠ w) := by
  decide +kernel
