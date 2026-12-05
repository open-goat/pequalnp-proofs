import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24729 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (h : Fin n),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) → (∀ v, v ≠ h → adj h v = true) →
    (¬ ∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) →
    ∃ (len : ℕ) (D : ℕ → Fin n → Fin n → Bool), len ≤ n ∧ (∃ i, i < len ∧ D i = adj) ∧
      ∀ i, i < len →
        ((∃ f : Fin 4 → Fin n, Function.Injective f ∧ ∀ x y, x ≠ y → D i (f x) (f y) = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b c : Fin n, D i a b = false ∧ D i b c = false ∧ D i a c = true ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else D i u v))) := by
  decide +kernel
