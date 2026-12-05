import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24738 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n), 1 ≤ k →
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ v, v ≠ a → adj a v = true) →
    ((∃ c : Fin n → Fin (k + 1), ∀ u v, adj u v = true → c u ≠ c v) ↔
     ∃ c : Fin n → Fin k, ∀ u v, u ≠ a → v ≠ a → adj u v = true → c u ≠ c v) := by
  decide +kernel
