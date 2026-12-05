import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24572 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Bool),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    (∃ b : Fin n → Bool, ∀ x y, adj x y = true → b x ≠ b y) →
    ∃ K : Finset (Fin n),
      (∀ x y, x ∈ K → adj x y = true → c x ≠ c y → y ∈ K) ∧
      ∀ x y, adj x y = true →
        (if x ∈ K then !(c x) else c x) ≠ (if y ∈ K then !(c y) else c y) := by
  decide +kernel
