import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24573 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3) (a b : Fin 3) (K : Finset (Fin n)),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    a ≠ b →
    ((∀ x y, adj x y = true →
        (if x ∈ K then Equiv.swap a b (c x) else c x) = (if y ∈ K then Equiv.swap a b (c y) else c y) →
        c x = c y) ↔
     (∀ x y, x ∈ K → y ∉ K → adj x y = true →
        ¬(c x = a ∧ c y = b) ∧ ¬(c x = b ∧ c y = a))) := by
  decide +kernel
