import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24961 :
  ∀ (j : ℕ),
    ¬ ∃ (c : Fin (2 * j + 3) → Fin 3) (s : Fin (2 * j + 3) → Fin 3) (w : Fin 3),
      (∀ u v : Fin (2 * j + 3), (u.val + 1) % (2 * j + 3) = v.val → c u ≠ c v) ∧
      (∀ u v : Fin (2 * j + 3), ((u.val + 1) % (2 * j + 3) = v.val ∨ (v.val + 1) % (2 * j + 3) = u.val) → s u ≠ c v) ∧
      (∀ u, s u ≠ w) := by
  decide +kernel
