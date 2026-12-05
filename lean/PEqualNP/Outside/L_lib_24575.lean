import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24575 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S T : Finset (Fin n)) (u v : Fin n),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    let P := fun c : Fin n → Fin 3 => ∀ x y, adj x y = true → c x ≠ c y;
    (∀ c c' : Fin n → Fin 3, P c → P c' → ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ S, c' w = π (c w)) →
    (∀ c c' : Fin n → Fin 3, P c → P c' → ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ T, c' w = π (c w)) →
    u ∈ S → u ∈ T → v ∈ S → v ∈ T →
    (∃ c : Fin n → Fin 3, P c ∧ c u ≠ c v) →
    ∀ c c' : Fin n → Fin 3, P c → P c' → ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ S ∪ T, c' w = π (c w) := by
  decide +kernel
