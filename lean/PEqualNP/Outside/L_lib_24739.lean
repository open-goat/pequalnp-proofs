import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24739 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ u v, u ≠ a → v ≠ a → adj a u = false → adj a v = false → adj u v = false) →
    ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ∃ b : Fin n → Bool, ∀ u v, adj a u = true → adj a v = true → adj u v = true → b u ≠ b v) := by
  decide +kernel
