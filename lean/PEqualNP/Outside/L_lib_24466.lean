import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24466 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n),
      adj a a = false → (∀ v, v ≠ a → adj a v = true) →
      ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
      (∃ b : Fin n → Bool, ∀ u v, u ≠ a → v ≠ a → adj u v = true → b u ≠ b v)) := by
  decide +kernel
