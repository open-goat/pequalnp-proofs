import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25036 :
  ∀ (n k d : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Finset (Fin k)),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, (S.filter (fun u : Fin n => adj v u = true)).card ≤ d) →
    (∀ v, d < (L v).card) →
    ∃ c : Fin n → Fin k, (∀ v, c v ∈ L v) ∧ ∀ u v, adj u v = true → c u ≠ c v := by
  decide +kernel
