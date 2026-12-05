import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25072 :
  ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop),
    (∀ x y, Adj x y → Adj y x) →
    ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
    (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
    ∀ u v : Fin s, u ≠ v →
    (c u = c v → ¬ ∃ c' : Fin s → Fin 3,
        ∀ x y, (Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) → c' x ≠ c' y) ∧
    (c u ≠ c v →
      (∀ x y, (Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) → c x ≠ c y) ∧
      ∀ c' : Fin s → Fin 3,
        (∀ x y, (Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) → c' x ≠ c' y) →
        ∃ π : Equiv.Perm (Fin 3), ∀ w, c' w = π (c w)) := by
  decide +kernel
