import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24581 :
  ∀ (m : ℕ) (g : Fin 3 → Fin 3) (c : Fin 3 × Fin 3 × Fin (m + 1) → Fin 3),
    (∀ x : Fin 3 × Fin 3 × Fin (m + 1), c x = x.1 ∨ c x = g x.1) →
    ∀ σ : Equiv.Perm (Fin 3), c ≠ (fun x => σ x.2.1) := by
  decide +kernel
