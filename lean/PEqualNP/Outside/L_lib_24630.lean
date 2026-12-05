import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24630 :
  ∀ C : (k : ℕ) → (Fin k → Fin k → Bool) → Prop,
    (∀ (k : ℕ) (g : Fin k → Fin k → Bool), (∀ u v, g u v = g v u) → (∀ u, g u u = false) →
        (∃ f : Fin 4 → Fin k, ∀ i j, i ≠ j → g (f i) (f j) = true) → C k g) →
    (∀ (n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
        (adjH : Fin m → Fin m → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
        (x1 y1 : Fin n1) (x2 y2 : Fin n2),
        C n1 adj1 → C n2 adj2 →
        (∀ u v, adjH u v = adjH v u) → (∀ u, adjH u u = false) →
        adj1 x1 y1 = true → adj2 x2 y2 = true → f1 x1 = f2 x2 →
        (∀ u v, adj1 u v = true → ¬ (u = x1 ∧ v = y1) → ¬ (u = y1 ∧ v = x1) → adjH (f1 u) (f1 v) = true) →
        (∀ u v, adj2 u v = true → ¬ (u = x2 ∧ v = y2) → ¬ (u = y2 ∧ v = x2) → adjH (f2 u) (f2 v) = true) →
        adjH (f1 y1) (f2 y2) = true →
        C m adjH) →
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
      (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
      C n adj := by
  decide +kernel
