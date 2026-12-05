import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24559 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    ∃ s : Fin n → Fin n → ℤ,
      (∀ x y, s y x = - s x y) ∧
      (∀ x y, adj x y = true → (s x y = 1 ∨ s x y = -1)) ∧
      (∀ q : Fin 4 → Fin n, (∀ j, adj (q j) (q (j + 1)) = true) →
        (∑ j, s (q j) (q (j + 1))) = 0) ∧
      (∀ q : Fin 3 → Fin n, (∀ j, adj (q j) (q (j + 1)) = true) →
        ((∑ j, s (q j) (q (j + 1))) = 3 ∨ (∑ j, s (q j) (q (j + 1))) = -3)) := by
  decide +kernel
