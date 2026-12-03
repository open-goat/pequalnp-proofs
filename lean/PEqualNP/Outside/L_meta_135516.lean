import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_meta_135516 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229783831312994560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [2, 5]⟩,
       ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [5, 8]⟩,
       ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [4, 7]⟩,
       ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [6, 10]⟩,
       ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [11, 12]⟩,
       ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [13, 16]⟩], 17⟩
    (by decide +kernel)
