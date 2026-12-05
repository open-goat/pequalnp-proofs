import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24457 :
  ∀ (n t : ℕ), 0 < t → ∀ (adj : Fin n → Fin n → Bool)
      (f : Fin n → Finset (Fin (3 * t))), (∀ v, (f v).card = t) →
      (∀ u v, adj u v = true → Disjoint (f u) (f v)) → ∀ (w : Fin n → ℕ),
      ∃ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, adj u v = false) ∧ ∑ v, w v ≤ 3 * ∑ v ∈ I, w v := by
  decide +kernel
