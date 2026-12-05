import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25470 :
  ∀ (n : ℕ) (adj H : Fin n → Fin n → Bool) (p : Fin n → ℕ) (Cl : (Fin n → Fin n → Bool) → Prop),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ u v, H u v = H v u) → (∀ u, H u u = false) → (∀ u v, adj u v = true → H u v = true) →
    (∀ u v, u ≠ v → p u ≠ p v) →
    (∀ v x y, x ≠ y → H v x = true → H v y = true → p v < p x → p v < p y → H x y = true) →
    let line : (Fin n → Fin n → Bool) → Prop := fun L =>
        (∀ u v, L u v = L v u) ∧ (∀ u v, adj u v = true → L u v = true) ∧ (∀ u v, L u v = true → H u v = true) ∧
        (∀ u v x y, L u v = true → adj u v = false → L x y = true → adj x y = false →
           (u = x ∨ H u x = true) ∧ (u = y ∨ H u y = true) ∧ (v = x ∨ H v x = true) ∧ (v = y ∨ H v y = true))
    (∀ L, line L → (∃ f : Fin 4 → Fin n, Function.Injective f ∧ ∀ i j, i ≠ j → L (f i) (f j) = true) → Cl L) →
    (∀ (L L1 L2 : Fin n → Fin n → Bool) (a b c : Fin n), line L → line L1 → line L2 → Cl L1 → Cl L2 →
       L a c = true → H a b = true → H b c = true →
       (∀ u v, L1 u v = true → L u v = true ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
       (∀ u v, L2 u v = true → L u v = true ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = b)) → Cl L) →
    (¬ ∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) →
    Cl adj := by
  decide +kernel
