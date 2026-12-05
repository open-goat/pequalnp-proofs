import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25045 :
  ∀ (n : ℕ) (R : Fin n × Bool → Fin n × Bool → Prop) (A : Fin n × Bool → Prop) (v : Fin n),
    (∀ p q, R p q → R (q.1, !q.2) (p.1, !p.2)) →
    (∀ p q, A p → R p q → A q) → (∀ p, A p → ¬ A (p.1, !p.2)) →
    ¬ A (v, true) → ¬ A (v, false) → ¬ Relation.TransGen R (v, true) (v, false) →
    let B : Fin n × Bool → Prop := fun q => A q ∨ q = (v, true) ∨ Relation.TransGen R (v, true) q
    (∀ p q, B p → R p q → B q) ∧ (∀ p, B p → ¬ B (p.1, !p.2)) := by
  decide +kernel
