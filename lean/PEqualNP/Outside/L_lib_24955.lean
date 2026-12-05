import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24955 :
  ∀ (n len : ℕ) (D : ℕ → Fin n → Fin n → Bool),
    (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → D i (f x) (f y) = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b c : Fin n, D i a c = true ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else D i u v)))) →
    ∀ (m : ℕ) (g : Fin n → Fin m) (i : ℕ), i < len → (∀ u v, D i u v = true → g u ≠ g v) →
      ∃ j, j ≤ i ∧ (∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → D j (f x) (f y) = true) ∧
        ∀ u v, D j u v = true → g u ≠ g v := by
  decide +kernel
