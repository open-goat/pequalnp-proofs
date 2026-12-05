import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24578 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    let P := fun c : Fin n → Fin 3 => ∀ x y, adj x y = true → c x ≠ c y;
    ((∀ c c' : Fin n → Fin 3, P c → P c' → ∃ π : Equiv.Perm (Fin 3), ∀ v ∈ S, c' v = π (c v)) ↔
     (∀ u ∈ S, ∀ v ∈ S,
        (∀ c : Fin n → Fin 3, P c → c u = c v) ∨ (∀ c : Fin n → Fin 3, P c → c u ≠ c v))) := by
  decide +kernel
