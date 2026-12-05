import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24579 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (u v : Fin n),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    adj u v = true →
    let P := fun c : Fin n → Fin 3 => ∀ x y, adj x y = true → c x ≠ c y;
    let Coh := fun S : Finset (Fin n) =>
      ∀ c c' : Fin n → Fin 3, P c → P c' → ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ S, c' w = π (c w);
    ∃ B : Finset (Fin n), u ∈ B ∧ v ∈ B ∧ Coh B ∧
      ∀ S : Finset (Fin n), u ∈ S → v ∈ S → Coh S → S ⊆ B := by
  decide +kernel
