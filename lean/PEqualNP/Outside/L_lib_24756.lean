import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24756 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (u v : Fin n),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    u ≠ v → adj u v = false → (∀ w, adj u w = true → adj v w = true) →
    ((∃ c : Fin n → Fin k, ∀ x y, adj x y = true → c x ≠ c y) ↔
     ∃ c : Fin n → Fin k, ∀ x y, x ≠ u → y ≠ u → adj x y = true → c x ≠ c y) := by
  decide +kernel
