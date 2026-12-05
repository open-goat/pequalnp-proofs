import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25020 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (M : (Fin n ⊕ (Fin n ⊕ Unit)) → (Fin n ⊕ (Fin n ⊕ Unit)) → Bool),
    (∀ u v, M (Sum.inl u) (Sum.inl v) = adj u v) →
    (∀ u v, M (Sum.inl u) (Sum.inr (Sum.inl v)) = adj u v) →
    (∀ u v, M (Sum.inr (Sum.inl u)) (Sum.inl v) = adj u v) →
    (∀ u v, M (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inl v)) = false) →
    (∀ u, M (Sum.inl u) (Sum.inr (Sum.inr ())) = false) → (∀ u, M (Sum.inr (Sum.inr ())) (Sum.inl u) = false) →
    (∀ u, M (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inr ())) = true) → (∀ u, M (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl u)) = true) →
    M (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) = false →
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ x y z, adj x y = true → adj y z = true → adj x z = true → False) →
    ∀ x y z, M x y = true → M y z = true → M x z = true → False := by
  decide +kernel
