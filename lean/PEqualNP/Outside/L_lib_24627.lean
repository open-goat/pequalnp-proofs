import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24627 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    (∀ a b : Fin n, a ≠ b → adj a b = false →
      ¬ ∃ c : Fin n → Fin 3, ∀ u v : Fin n,
        (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else adj u v) = true → c u ≠ c v) →
    ∀ x y z, adj x y = false → adj y z = false → adj x z = false := by
  decide +kernel
