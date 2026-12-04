import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_2582 :
  ∀ (n m p : Nat) (A : Fin n → Fin m → Bool) (row : Fin p ↪ Fin n) (col : Fin p ↪ Fin m),
    (∀ i, A (row i) (col i) = false) →
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.TopForm.IsAO2 (n+m) C → C.output < n+m+C.size →
      PEqualNP.Represents.Represents A C →
      let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
      let f := ((Finset.range C.size).filter (fun j => 2 ≤ pins.count (n+m+j))).card
      let privatePair := fun (i : Fin p) =>
        pins.count (row i).val ≤ 1 ∧ pins.count (n+(col i).val) ≤ 1
      let exposed := fun (i j : Fin p) =>
        A (row i) (col j) = true ∧
        ∃ (u : Fin n) (v : Fin m), A u v = false ∧ A (row i) v = true ∧ A u (col j) = true
      ∃ color : Fin p → Fin (f+1), ∀ i j,
        privatePair i → privatePair j → exposed i j → exposed j i → color i ≠ color j := by
  decide +kernel
