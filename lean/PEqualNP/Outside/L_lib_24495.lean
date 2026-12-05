import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24495 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∃ c : Fin n → Fin 3, ∀ x y, adj x y = true → c x ≠ c y) ↔
    ∃ (ord : List (Fin n)) (c : Fin n → Fin 3), ord.Nodup ∧ (∀ v, v ∈ ord) ∧
      (∀ x y, adj x y = true → c x ≠ c y) ∧
      ∀ v, ∀ k : Fin 3, k < c v → ∃ u, (adj u v = true ∨ adj v u = true) ∧ c u = k ∧ ord.idxOf u < ord.idxOf v := by
  decide +kernel
