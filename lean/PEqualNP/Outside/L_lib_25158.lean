import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25158 :
  ∀ (k : ℕ) (c s : ℕ → Fin 3) (w : Fin 3),
    (∀ i, i < 2 * k → c i ≠ c (i + 1) ∧ c i ≠ s (i + 1)) →
    (∀ i, 1 ≤ i → i < 2 * k → s i ≠ c (i + 1)) →
    (∀ i, 1 ≤ i → i ≤ 2 * k → s i ≠ w) →
    c 0 ≠ w →
    (c (2 * k) ≠ w → c (2 * k) = c 0) ∧ (c (2 * k) = w → s (2 * k) = c 0) := by
  decide +kernel
