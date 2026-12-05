import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24751 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (K : Finset (Fin n)),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ u v, u ∈ K → v ∈ K → u ≠ v → adj u v = true) →
    (∀ u v, u ∉ K → v ∉ K → adj u v = false) →
    ((∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ¬ ∃ f : Fin (k + 1) → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) := by
  decide +kernel
