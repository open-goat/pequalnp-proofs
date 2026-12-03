import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132412

open PEqualNP.CircuitLowerBounds

-- The desk's gates, in order, with input wires 0 through 5.
def circ : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [6, 11]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.or, [7, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132412

open PEqualNP.Outside.L_meta_132412 in
theorem PEqualNP.Outside.L_meta_132412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914947331833716974 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  apply PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay circ
  decide +kernel
