import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134529

open PEqualNP.CircuitLowerBounds

/-- The circuit from the posted sketch, with inputs numbered 0 through 5. -/
private def circ : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [7, 12]⟩,
    ⟨GateOp.and, [11, 13]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.or, [9, 14]⟩,
    ⟨GateOp.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134529

open PEqualNP.Outside.L_meta_134529 in
theorem PEqualNP.Outside.L_meta_134529 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8573445192332410368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay circ (by decide +kernel)
