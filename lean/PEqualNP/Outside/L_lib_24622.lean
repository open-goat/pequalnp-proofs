import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24622 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
    let q : Fin n → Fin n := fun x => if x = b then a else x
    let adjQ : Fin n → Fin n → Prop := fun x y => ∃ u v : Fin n, q u = x ∧ q v = y ∧ adj u v = true
    ((∃ c' : Fin n → Fin 3, ∀ x y, adjQ x y → c' x ≠ c' y) ↔
     (∃ c : Fin n → Fin 3, (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = c b)) := by
  decide +kernel
