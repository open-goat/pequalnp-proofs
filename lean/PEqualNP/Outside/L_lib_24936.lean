import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24936 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ x y z, adj x y = true → adj y z = true → adj x z = false) →
    ∀ a b d e : Fin n, a ≠ b → d ≠ e →
      (∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y →
        (adj (f x) (f y) = true ∨ (f x = a ∧ f y = b) ∨ (f x = b ∧ f y = a) ∨ (f x = d ∧ f y = e) ∨ (f x = e ∧ f y = d))) →
      adj a d = true ∧ adj a e = true ∧ adj b d = true ∧ adj b e = true := by
  decide +kernel
