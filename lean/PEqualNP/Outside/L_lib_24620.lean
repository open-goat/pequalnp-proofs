import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24620 :
  ∀ (n : ℕ) (adj adj' : Fin n → Fin n → Bool),
    (∀ u v, adj u v = true → adj' u v = true) →
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    ¬ ∃ c : Fin n → Fin 3, ∀ u v, adj' u v = true → c u ≠ c v := by
  decide +kernel
