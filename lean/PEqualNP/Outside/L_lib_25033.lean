import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25033 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c c' : Fin n → Fin 3),
    (∀ u v, adj u v = true → c u ≠ c v) → (∀ u v, adj u v = true → c' u ≠ c' v) →
    (∀ x, c x = 2 ↔ c' x = 2) →
    (∀ x, c x ≠ c' x → (c x = 0 ∧ c' x = 1) ∨ (c x = 1 ∧ c' x = 0)) ∧
    (∀ u v, adj u v = true → c u ≠ 2 → c v ≠ 2 → (c u = c' u ↔ c v = c' v)) := by
  decide +kernel
