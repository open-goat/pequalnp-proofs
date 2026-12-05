import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25037 :
  ∀ (j k : ℕ) (L : Fin (2 * j + 2) → Finset (Fin k)), (∀ v, 2 ≤ (L v).card) →
    ∃ c : Fin (2 * j + 2) → Fin k, (∀ v, c v ∈ L v) ∧
      ∀ u v : Fin (2 * j + 2), (u.val + 1) % (2 * j + 2) = v.val → c u ≠ c v := by
  decide +kernel
