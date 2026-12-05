import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24675 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (I K : Finset (Fin n)), 1 ≤ n →
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    (∀ a b c d : Fin n, a ≠ c → b ≠ d → a ≠ d → adj a b = true → adj b c = true → adj c d = true →
      (adj a c = true ∨ adj b d = true ∨ adj a d = true)) →
    (∀ u ∈ I, ∀ v ∈ I, adj u v = false) → (∀ v, v ∉ I → ∃ u ∈ I, adj u v = true) →
    (∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v = true) → (∀ v, v ∉ K → ∃ u ∈ K, adj u v = false) →
    ∃ v, v ∈ I ∧ v ∈ K := by
  decide +kernel
