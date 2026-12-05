import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24558 :
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, (S.filter (fun u : Fin n => adj v u = true)).card ≤ d) →
    ∃ c : Fin n → Fin (d + 1), ∀ u v, adj u v = true → c u ≠ c v := by
  decide +kernel
