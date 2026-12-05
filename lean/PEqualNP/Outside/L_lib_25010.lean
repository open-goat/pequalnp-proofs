import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25010 :
  ∀ (n : ℕ) (adj H : Fin n → Fin n → Bool) (v : Fin n) (col : Fin n → Fin 3),
    (∀ u w, adj u w = adj w u) → (∀ u, adj u u = false) →
    (∀ u w, H u w = H w u) → (∀ u, H u u = false) → (∀ u w, adj u w = true → H u w = true) →
    (∀ x y, x ≠ y → H v x = true → H v y = true → H x y = true) →
    (∀ x, H v x = true → adj v x = true) →
    (¬ ∃ f : Fin 4 → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) →
    (∀ u w, u ≠ v → w ≠ v → adj u w = true → col u ≠ col w) →
    (∀ u w, u ≠ v → w ≠ v → H u w = true → adj u w = false → col u = col w) →
    ∃ k : Fin 3,
      (∀ u w, adj u w = true → (if u = v then k else col u) ≠ (if w = v then k else col w)) ∧
      (∀ u w, H u w = true → adj u w = false → (if u = v then k else col u) = (if w = v then k else col w)) := by
  decide +kernel
