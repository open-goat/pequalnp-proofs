import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24461 :
  ∀ (n : ℕ) (Adj : Fin n → Fin n → Prop),
      (∃ c : Fin n → Fin 3, ∀ x y, Adj x y → c x ≠ c y) ↔
      ∃ (I : Fin n → Prop) (g : Fin n → Bool), (∀ x y, I x → I y → ¬ Adj x y) ∧
        (∀ x, ¬ I x → ∃ y, I y ∧ (Adj x y ∨ Adj y x)) ∧
        (∀ x y, ¬ I x → ¬ I y → Adj x y → g x ≠ g y) := by
  decide +kernel
