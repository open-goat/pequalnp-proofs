import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24628 :
  ∀ (n : ℕ) (P : (Fin n → Fin n → Bool) → Prop),
    (∀ adj : Fin n → Fin n → Bool, (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
       (∀ x y z, adj x y = false → adj y z = false → adj x z = false) → P adj) →
    (∀ (adj : Fin n → Fin n → Bool) (a b c : Fin n),
       (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
       adj a b = false → adj b c = false → adj a c = true →
       P (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else adj u v) →
       P (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else adj u v) →
       P adj) →
    ∀ adj : Fin n → Fin n → Bool, (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) → P adj := by
  decide +kernel
