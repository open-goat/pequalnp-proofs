import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25318 :
  ∀ (n1 n2 m : ℕ) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m) (x1 : Fin n1) (x2 : Fin n2),
    (∀ u v, f1 u = f1 v → u = v) → (∀ u v, f2 u = f2 v → u = v) →
    f1 x1 = f2 x2 →
    (∀ u v, f1 u = f2 v → u = x1 ∧ v = x2) →
    (∀ a : Fin m, (∃ u, f1 u = a) ∨ ∃ v, f2 v = a) →
    m + 1 = n1 + n2 := by
  decide +kernel
