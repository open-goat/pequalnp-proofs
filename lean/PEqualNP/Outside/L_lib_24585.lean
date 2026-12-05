import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24585 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    let adjX : (Fin n ⊕ Fin n ⊕ Unit) → (Fin n ⊕ Fin n ⊕ Unit) → Bool := fun a b =>
      Sum.elim
        (fun x : Fin n => Sum.elim (fun y : Fin n => adj x y)
          (Sum.elim (fun y : Fin n => decide (x = y)) (fun _ : Unit => false)) b)
        (Sum.elim
          (fun x : Fin n => Sum.elim (fun y : Fin n => decide (x = y))
            (Sum.elim (fun _ : Fin n => false) (fun _ : Unit => true)) b)
          (fun _ : Unit => Sum.elim (fun _ : Fin n => false)
            (Sum.elim (fun _ : Fin n => true) (fun _ : Unit => false)) b))
        a;
    (∃ c : Fin n → Fin 3, ∀ x y, adj x y = true → c x ≠ c y) ↔
    ∃ c : (Fin n ⊕ Fin n ⊕ Unit) → Fin 3, ∀ a b, adjX a b = true → c a ≠ c b := by
  decide +kernel
