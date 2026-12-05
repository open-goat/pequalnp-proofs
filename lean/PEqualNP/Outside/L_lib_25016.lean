import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25016 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (u w x : Fin n),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    (∀ a b, adj a b = true → ∃ c : Fin n → Fin 3,
       ∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
    adj u x = true → u ≠ w → adj u w = false →
    ∃ y, adj u y = true ∧ adj w y = false := by
  decide +kernel
