import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25030 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3) (h : Fin n) (k : ℕ) (f : ℕ → Fin n),
    (∀ u v, adj u v = true → c u ≠ c v) →
    (∀ i, i ≤ k → adj h (f i) = true) → (∀ i, i < k → adj (f i) (f (i + 1)) = true) →
    ∀ i, i ≤ k → c (f i) = c (f (i % 2)) := by
  decide +kernel
