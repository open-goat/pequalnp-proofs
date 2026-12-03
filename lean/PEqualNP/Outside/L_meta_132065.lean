import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_132065 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229573463268029562 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨GateOp.and, [0, 1]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.and, [4, 5]⟩,
      ⟨GateOp.or, [7, 8]⟩,
      ⟨GateOp.or, [0, 9]⟩,
      ⟨GateOp.not, [9]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.and, [6, 9]⟩,
      ⟨GateOp.or, [11, 12]⟩,
      ⟨GateOp.not, [13]⟩,
      ⟨GateOp.or, [4, 15]⟩,
      ⟨GateOp.and, [10, 14]⟩,
      ⟨GateOp.and, [16, 17]⟩], 18⟩ (by decide +kernel)
