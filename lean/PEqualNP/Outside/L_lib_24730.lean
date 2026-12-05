import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24730 :
  ∀ (n : ℕ) (adj H : Fin n → Fin n → Bool) (p : Fin n → ℕ),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ u v, H u v = H v u) → (∀ u, H u u = false) → (∀ u v, adj u v = true → H u v = true) →
    (∀ u v, u ≠ v → p u ≠ p v) →
    (∀ v x y, x ≠ y → H v x = true → H v y = true → p v < p x → p v < p y → H x y = true) →
    (∀ a b c, H a b = true → H b c = true → adj a c = true → adj a b = false → adj b c = false → False) →
    (¬ ∃ f : Fin 4 → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) →
    ∃ col : Fin n → Fin 3, (∀ u v, adj u v = true → col u ≠ col v) ∧ (∀ u v, H u v = true → adj u v = false → col u = col v) := by
  decide +kernel
