import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24740 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (b : Fin n → Bool) (p : Fin (k + 1) → Fin n),
    (∀ u v, adj u v = true → b u ≠ b v) →
    (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) →
    (b (p 0) = b (p (Fin.last k)) ↔ Even k) := by
  decide +kernel
