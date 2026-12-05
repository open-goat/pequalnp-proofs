import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24580 :
  ∀ (m : ℕ) (c : Fin 3 × Fin 3 × Fin m → Fin 3),
    (∀ x y : Fin 3 × Fin 3 × Fin m, x.1 ≠ y.1 → x.2.1 ≠ y.2.1 → c x ≠ c y) →
    ∃ σ : Equiv.Perm (Fin 3), c = (fun x => σ x.1) ∨ c = (fun x => σ x.2.1) := by
  decide +kernel
