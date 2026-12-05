import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24468 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Finset (Fin 3)),
    (∀ u v, adj u v = adj v u) → (∀ v, adj v v = false) → (∀ v, (L v).card = 2) →
    ((¬ ∃ c : Fin n → Fin 3, (∀ v, c v ∈ L v) ∧ ∀ u v, adj u v = true → c u ≠ c v) ↔
     ∃ (v : Fin n) (a b : Fin 3), a ∈ L v ∧ b ∈ L v ∧ a ≠ b ∧
       Relation.ReflTransGen
         (fun (p q : Fin n × Fin 3) => adj p.1 q.1 = true ∧ p.2 ∈ L q.1 ∧ q.2 ∈ L q.1 ∧ p.2 ≠ q.2)
         (v, a) (v, b) ∧
       Relation.ReflTransGen
         (fun (p q : Fin n × Fin 3) => adj p.1 q.1 = true ∧ p.2 ∈ L q.1 ∧ q.2 ∈ L q.1 ∧ p.2 ≠ q.2)
         (v, b) (v, a)) := by
  decide +kernel
