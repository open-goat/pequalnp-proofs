import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25046 :
  ∀ (n : ℕ) (R : Fin n × Bool → Fin n × Bool → Prop),
    (∀ p q, R p q → R (q.1, !q.2) (p.1, !p.2)) →
    (¬ ∃ v : Fin n, Relation.TransGen R (v, true) (v, false) ∧ Relation.TransGen R (v, false) (v, true)) →
    ∃ σ : Fin n → Bool, ∀ p q : Fin n × Bool, R p q → σ p.1 = p.2 → σ q.1 = q.2 := by
  decide +kernel
