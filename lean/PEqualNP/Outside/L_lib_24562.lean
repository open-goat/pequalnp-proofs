import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24562 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    ∃ w : (Fin n → Fin 3) → ℚ,
      (∀ c, 0 ≤ w c) ∧
      (∀ c, w c ≠ 0 → ∀ u v, adj u v = true → c u ≠ c v) ∧
      (∑ c, w c) = 1 ∧
      ∀ (v : Fin n) (k : Fin 3), (∑ c, if c v = k then w c else 0) = (1 : ℚ) / 3 := by
  decide +kernel
