import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24596 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) → adj a b = true →
    (∀ v, v ≠ a → v ≠ b → (adj a v = true ∨ adj b v = true)) →
    let rest : Fin n → Prop := fun v => v ≠ a ∧ v ≠ b
    let same : Fin n → Fin n → Prop := fun u v =>
      adj a u = adj a v ∧ adj b u = adj b v ∧ ¬ (adj a u = true ∧ adj b u = true)
    let step : Fin n × Bool → Fin n × Bool → Prop := fun p q =>
      rest p.1 ∧ rest q.1 ∧
      ((p.2 = true ∧ q.2 = false ∧ adj p.1 q.1 = true) ∨
       (p.2 = false ∧ q.2 = true ∧
         ((adj p.1 q.1 = true ∧ same p.1 q.1) ∨ (p.1 = q.1 ∧ adj a q.1 = true ∧ adj b q.1 = true))))
    ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
      ¬ ∃ v : Fin n, Relation.TransGen step (v, true) (v, false) ∧ Relation.TransGen step (v, false) (v, true)) := by
  decide +kernel
