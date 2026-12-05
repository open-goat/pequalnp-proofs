import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24733 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    ((∀ x y z, adj x y = false → adj y z = false → adj x z = false) ↔
     (∀ u v, adj u v = false → ∀ w, adj u w = adj v w)) := by
  decide +kernel
