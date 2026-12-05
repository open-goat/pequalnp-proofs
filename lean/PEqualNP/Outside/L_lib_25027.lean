import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25027 :
  ∀ (j : ℕ) (c : Fin (2 * j + 1) → Fin 3),
    (∀ u v : Fin (2 * j + 1), (u.val + 1) % (2 * j + 1) = v.val → c u ≠ c v) →
    ∀ k : Fin 3, ∃ v, c v = k := by
  decide +kernel
