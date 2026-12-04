import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_18962 :
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Prop)
    (P : (Fin n → Finset (Fin 3)) → Option (Fin n → Finset (Fin 3))),
    (∀ (D : Fin n → Finset (Fin 3)) (c : Fin n → Fin 3),
      (∀ u v : Fin n, adj u v → c u ≠ c v) →
      (∀ v : Fin n, c v ∈ D v) →
      ∃ D2 : Fin n → Finset (Fin 3), P D = some D2 ∧ ∀ v : Fin n, c v ∈ D2 v) →
    let fl : ((Fin n → Finset (Fin 3)) → Option (Fin n → Finset (Fin 3))) →
        (Fin n → Finset (Fin 3)) → Option (Fin n → Finset (Fin 3)) :=
      fun Q D => Q (fun v => (D v).filter (fun a => (Q (Function.update D v {a})).isSome = true));
    ∀ (D : Fin n → Finset (Fin 3)) (c : Fin n → Fin 3),
      (∀ u v : Fin n, adj u v → c u ≠ c v) →
      (∀ v : Fin n, c v ∈ D v) →
      ∃ D2 : Fin n → Finset (Fin 3),
        Nat.iterate fl d P D = some D2 ∧ ∀ v : Fin n, c v ∈ D2 v := by
  decide +kernel
