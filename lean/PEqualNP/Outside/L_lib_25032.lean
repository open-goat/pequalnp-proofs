import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25032 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ∃ S : Finset (Fin n), (∀ u v, u ∈ S → v ∈ S → adj u v = false) ∧
       ∃ b : Fin n → Bool, ∀ u v, u ∉ S → v ∉ S → adj u v = true → b u ≠ b v) := by
  decide +kernel
