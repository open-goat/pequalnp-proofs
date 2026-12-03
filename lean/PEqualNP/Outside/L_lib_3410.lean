import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_3410 :
  let header := fun z : Nat => List.replicate z true ++ [false]
  let pairs := fun n : Nat => (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => decide (i < j))).map (fun j => (i,j)))
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (c : Nat), (∀ i, Finite (M.tm.Γ i)) ∧
  ∀ (n t : Nat) (allowed : Fin n × Fin n → Bool) (w : Fin n × Fin n → Nat),
    let ends := fun e : Fin n × Fin n => ({e.1, e.2} : Finset (Fin n))
    let matching := fun S : Finset (Fin n × Fin n) =>
      S ⊆ (pairs n).toFinset ∧ (∀ e ∈ S, allowed e = true) ∧
      (∀ e ∈ S, ∀ z ∈ S, e ≠ z → Disjoint (ends e) (ends z)) ∧ S.card = t
    let input := header n ++ header t ++ (pairs n).flatMap (fun e => [allowed e] ++ header (w e))
    ∃ out : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (input.map M.inputAlphabet.invFun)
        (some (out.map M.outputAlphabet.invFun)) ((input.length+2)^c)) ∧
      ((¬ ∃ S, matching S) → out = [false]) ∧
      ((∃ S, matching S) → ∃ S, matching S ∧ (∀ S', matching S' → S'.sum w ≤ S.sum w) ∧
        out = [true] ++ (pairs n).map (fun e => decide (e ∈ S)) ++ header (S.sum w)) := by
  decide +kernel
