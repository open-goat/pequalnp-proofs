import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25362 :
  ∀ (c : Bool) (l : Fin 4 → Bool → Fin 3),
    (∀ i : Fin 4, l i false ≠ l i true) → (∃ k : Fin 3, ∀ (i : Fin 4) (t : Bool), l i t ≠ k) → (((l 0 false = l 1 false) ↔ (l 2 false = l 3 false)) ↔ c = false) →
    ∃ m n : Bool → Bool → Fin 3,
    (∀ a b : Bool, m a b ≠ l 0 a ∧ m a b ≠ l 1 b ∧ n a b ≠ l 2 a ∧ n a b ≠ l 3 b) ∧
    (∀ b : Bool, m false b ≠ m true b ∧ n false b ≠ n true b) ∧
    (∀ a b g d : Bool, xor (xor a b) (xor g d) = !c → m a b ≠ n g d) := by
  decide +kernel
