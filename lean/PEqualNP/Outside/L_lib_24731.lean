import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24731 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b c : Fin n),
    adj a c = true →
    (¬ ∃ col : Fin n → Fin 3, ∀ u v, (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else adj u v) u v = true → col u ≠ col v) →
    ((∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) ↔
     (∃ col : Fin n → Fin 3, ∀ u v, (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else adj u v) u v = true → col u ≠ col v)) := by
  decide +kernel
