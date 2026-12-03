import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_134001 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446368843639267491 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [1, 3]⟩,
      ⟨GateOp.and, [6, 8]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.not, [6]⟩,
      ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [11, 13]⟩,
      ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [7, 16]⟩,
      ⟨GateOp.or, [15, 17]⟩], 18⟩ (by decide +kernel)
