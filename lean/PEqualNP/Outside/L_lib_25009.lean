import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25009 :
  ∀ (n : ℕ) (adj H : Fin n → Fin n → Bool) (v k0 : Fin n) (col : Fin n → Fin 3),
    (∀ u w, adj u w = adj w u) → (∀ u, adj u u = false) →
    (∀ u w, H u w = H w u) → (∀ u, H u u = false) → (∀ u w, adj u w = true → H u w = true) →
    (∀ x y, x ≠ y → H v x = true → H v y = true → H x y = true) →
    (∀ a b c, H a b = true → H b c = true → adj a c = true → adj a b = false → adj b c = false → False) →
    (∀ u w, u ≠ v → w ≠ v → adj u w = true → col u ≠ col w) →
    (∀ u w, u ≠ v → w ≠ v → H u w = true → adj u w = false → col u = col w) →
    H v k0 = true → adj v k0 = false →
    let col' : Fin n → Fin 3 := fun u => if u = v then col k0 else col u
    (∀ u w, adj u w = true → col' u ≠ col' w) ∧ (∀ u w, H u w = true → adj u w = false → col' u = col' w) := by
  decide +kernel
