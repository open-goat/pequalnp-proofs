import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24592 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    (∀ a b c d : Fin n, a ≠ c → b ≠ d → a ≠ d → adj a b = true → adj b c = true → adj c d = true →
      (adj a c = true ∨ adj b d = true ∨ adj a d = true)) →
    (∀ s : Finset (Fin n), (∀ u ∈ s, ∀ v ∈ s, u ≠ v → adj u v = true) → s.card ≤ k) →
    ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v := by
  decide +kernel
