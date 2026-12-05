import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24469 :
  ∀ (p c : ℕ), 2 ≤ p → ∀ f : (Fin p → Fin 3) → Fin c,
    (∀ x y : Fin p → Fin 3, (∀ i, x i ≠ y i) → f x ≠ f y) →
    ¬ (∀ x : Fin p → Fin 3, f (fun i => x (finRotate p i)) = f x) := by
  decide +kernel
