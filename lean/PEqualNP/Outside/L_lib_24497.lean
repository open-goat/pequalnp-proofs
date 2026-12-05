import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24497 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∃ c : Fin n × Fin 3 → Fin 3, ∀ p q : Fin n × Fin 3,
        ((p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (adj p.1 q.1 = true ∧ p.2 = q.2)) → c p ≠ c q) ↔
    (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) := by
  decide +kernel
