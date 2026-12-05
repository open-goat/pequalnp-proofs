import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25015 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (f : Fin 4 → Fin n),
    (∀ u, adj u u = false) →
    (∀ a b, adj a b = true → ∃ c : Fin n → Fin 3,
       ∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
    (∀ i j, i ≠ j → adj (f i) (f j) = true) →
    ∀ a b, adj a b = true → (∃ i, f i = a) ∧ (∃ j, f j = b) := by
  decide +kernel
