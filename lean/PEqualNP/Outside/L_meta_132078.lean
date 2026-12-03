import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132078

open PEqualNP.CircuitLowerBounds

/-- The inputs are wires 0–5, followed by one wire per gate in list order. -/
private def circuit132078 : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.or, [2, 11]⟩,
    ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132078

theorem PEqualNP.Outside.L_meta_132078 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374122417324946933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_132078.circuit132078 (by decide +kernel)
