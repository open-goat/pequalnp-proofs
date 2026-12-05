import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_25029 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b x y : Fin n) (c : Fin n → Fin 3),
    adj a b = true → adj a x = true → adj b x = true → adj a y = true → adj b y = true →
    ((∀ u v, adj u v = true → c u ≠ c v) ↔
     (∀ u v, (adj u v = true ∨ (u = x ∧ adj y v = true) ∨ (v = x ∧ adj u y = true)) → c u ≠ c v)) := by
  decide +kernel
