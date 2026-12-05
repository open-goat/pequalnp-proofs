import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25031 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3) (a b : Fin n),
    (∀ u v, adj u v = adj v u) →
    (∀ u v, adj u v = true → c u ≠ c v) → c a ≠ c b →
    ¬ Relation.ReflTransGen (fun p q : Fin n => adj p q = true ∧ (c q = c a ∨ c q = c b)) a b →
    ∃ c' : Fin n → Fin 3, (∀ u v, adj u v = true → c' u ≠ c' v) ∧ c' a = c' b ∧ c' b = c b ∧
      ∀ x, c x ≠ c a → c x ≠ c b → c' x = c x := by
  decide +kernel
