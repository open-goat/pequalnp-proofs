import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25017 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (v : Fin n) (S : Finset (Fin n)),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    (∀ a b, adj a b = true → ∃ c : Fin n → Fin 3,
       ∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
    v ∉ S → (∀ x y, x ∈ S → y ∉ S → y ≠ v → adj x y = false) →
    (∀ x y, (x ∈ S ∨ x = v) → (y ∈ S ∨ y = v) → adj x y = false) ∨
    (∀ x y, x ∉ S → y ∉ S → adj x y = false) := by
  decide +kernel
