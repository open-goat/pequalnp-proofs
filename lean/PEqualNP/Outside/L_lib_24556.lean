import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24556 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (o : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) →
    (∀ u v, adj u v = true → o u v ≠ o v u) →
    (∀ w x y z : Fin n, adj w x = true → adj x y = true → adj y z = true →
        ¬ (o w x = true ∧ o x y = true ∧ o y z = true)) →
    ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v := by
  decide +kernel
