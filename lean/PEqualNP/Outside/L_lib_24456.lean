import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24456 :
  ∀ (n : ℕ) (Adj : Fin n → Fin n → Prop)
      (c : Fin n → Fin 3), (∀ x y, Adj x y → c x ≠ c y) →
      ∀ (w : Fin n → ℕ) (B : ℕ),
      (∀ (S : Finset (Fin n)) (g : Fin n → Bool),
        (∀ x ∈ S, ∀ y ∈ S, Adj x y → g x ≠ g y) → ∑ v ∈ S, w v ≤ B) →
      2 * ∑ v, w v ≤ 3 * B := by
  decide +kernel
