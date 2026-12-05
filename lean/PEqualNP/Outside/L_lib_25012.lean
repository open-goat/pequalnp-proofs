import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25012 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n) (c : Fin n → Fin 3),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    adj a b = true →
    (∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
    c a = c b ∧ ∀ k : Fin 3, k ≠ c a →
      (∃ y, adj a y = true ∧ c y = k) ∧ (∃ y, adj b y = true ∧ c y = k) := by
  decide +kernel
