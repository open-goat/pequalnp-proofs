import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24565 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) →
    (∀ v : Fin n, ¬ Relation.ReflTransGen
      (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) (v, false) (v, true)) →
    ∃ b : Fin n → Bool, ∀ u v, adj u v = true → b u ≠ b v := by
  decide +kernel
