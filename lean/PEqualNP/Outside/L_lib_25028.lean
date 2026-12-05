import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25028 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3) (k : ℕ) (f : ℕ → Fin n),
    (∀ u v, adj u v = true → c u ≠ c v) →
    (∀ i, i < k → ∃ a b, adj a b = true ∧ adj a (f i) = true ∧ adj b (f i) = true ∧
        adj a (f (i + 1)) = true ∧ adj b (f (i + 1)) = true) →
    c (f 0) = c (f k) := by
  decide +kernel
