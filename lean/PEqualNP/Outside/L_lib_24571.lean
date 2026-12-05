import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24571 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Bool) (u v : Fin n),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    adj u v = true → c u = c v →
    Relation.ReflTransGen (fun p q : Fin n => adj p q = true ∧ c p ≠ c q) u v →
    ¬ ∃ b : Fin n → Bool, ∀ x y, adj x y = true → b x ≠ b y := by
  decide +kernel
