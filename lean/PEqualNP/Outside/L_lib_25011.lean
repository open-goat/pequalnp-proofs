import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25011 :
  ∀ (n : ℕ) (adj H : Fin n → Fin n → Bool) (p : Fin n → ℕ),
    (∀ u w, adj u w = adj w u) → (∀ u, adj u u = false) →
    (∀ u w, H u w = H w u) → (∀ u, H u u = false) → (∀ u w, adj u w = true → H u w = true) →
    (∀ u v, u ≠ v → p u ≠ p v) →
    (∀ v x y, x ≠ y → H v x = true → H v y = true → p v < p x → p v < p y → H x y = true) →
    (∀ a b c, H a b = true → H b c = true → H a c = true → adj a b = false → adj b c = false → False) →
    ((∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) ↔
     ¬ ∃ f : Fin 4 → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) := by
  decide +kernel
