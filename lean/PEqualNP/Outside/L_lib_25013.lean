import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25013 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n) (c : Fin n → Fin 3) (j : Fin 3),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    adj a b = true →
    (∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
    j ≠ c a →
    Relation.ReflTransGen (fun p q : Fin n => adj p q = true ∧ ¬ (p = a ∧ q = b) ∧ ¬ (p = b ∧ q = a) ∧
        (c q = c a ∨ c q = j)) a b := by
  decide +kernel
