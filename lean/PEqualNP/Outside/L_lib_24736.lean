import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24736 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∃ v, v ∈ S) → (∃ v, v ∉ S) →
    (∀ u v, u ∈ S → v ∉ S → adj u v = true) →
    ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
     (((∀ u v, u ∈ S → v ∈ S → adj u v = false) ∧
        ∃ b : Fin n → Bool, ∀ u v, u ∉ S → v ∉ S → adj u v = true → b u ≠ b v) ∨
      ((∀ u v, u ∉ S → v ∉ S → adj u v = false) ∧
        ∃ b : Fin n → Bool, ∀ u v, u ∈ S → v ∈ S → adj u v = true → b u ≠ b v))) := by
  decide +kernel
