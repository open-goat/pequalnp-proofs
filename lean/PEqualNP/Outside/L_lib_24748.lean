import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24748 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (b b' : Fin n → Bool) (u v : Fin n),
    (∀ x y, adj x y = true → b x ≠ b y) →
    (∀ x y, adj x y = true → b' x ≠ b' y) →
    Relation.ReflTransGen (fun x y : Fin n => adj x y = true) u v →
    (b u = b' u ↔ b v = b' v) := by
  decide +kernel
