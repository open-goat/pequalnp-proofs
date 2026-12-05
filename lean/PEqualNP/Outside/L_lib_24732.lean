import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24732 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (h : Fin n),
    (∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) →
    ∃ s : Fin n → Bool,
      (∀ u v, adj h u = true → adj h v = true → adj u v = true → s u ≠ s v) ∧
      (∀ u v x y, adj h u = true → adj h v = true → adj x y = true →
         adj x u = true → adj y u = true → adj x v = true → adj y v = true → s u = s v) := by
  decide +kernel
