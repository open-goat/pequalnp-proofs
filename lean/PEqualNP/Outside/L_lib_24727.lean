import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24727 :
  ∀ (n len : ℕ) (D : ℕ → Fin n → Fin n → Bool),
    (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → D i (f x) (f y) = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b c : Fin n, D i a c = true ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else D i u v)))) →
    ∀ i, i < len → ¬ ∃ col : Fin n → Fin 3, ∀ u v, D i u v = true → col u ≠ col v := by
  decide +kernel
