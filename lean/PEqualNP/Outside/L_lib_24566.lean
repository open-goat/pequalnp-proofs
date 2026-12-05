import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24566 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (u v : Fin n) (x : Bool),
    Relation.ReflTransGen
      (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) (u, false) (v, x) →
    ∃ (k : ℕ) (p : Fin (k + 1) → Fin n), p 0 = u ∧ p (Fin.last k) = v ∧
      (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) ∧ (x = true ↔ Odd k) := by
  decide +kernel
