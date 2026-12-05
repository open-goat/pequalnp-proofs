import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25159 :
  ∀ (j : ℕ) (c s : Fin (2 * j + 3) → Fin 3) (w : Fin 3),
    (∀ u v : Fin (2 * j + 3), (u.val + 1) % (2 * j + 3) = v.val → c u ≠ c v) →
    (∀ u v : Fin (2 * j + 3), u.val ≠ 0 → ((u.val + 1) % (2 * j + 3) = v.val ∨ (v.val + 1) % (2 * j + 3) = u.val) → s u ≠ c v) →
    (∀ u : Fin (2 * j + 3), u.val ≠ 0 → s u ≠ w) →
    ∀ z : Fin (2 * j + 3), z.val = 0 → c z = w := by
  decide +kernel
