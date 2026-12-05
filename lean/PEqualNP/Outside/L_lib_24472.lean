import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24472 :
  ∀ (v : ℕ) (S S' : Finset (Fin v)), S.card = S'.card →
    ∃ π : Equiv.Perm (Fin v), S.map π.toEmbedding = S' := by
  decide +kernel
