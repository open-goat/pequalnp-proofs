import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135063

open PEqualNP.CircuitLowerBounds

-- The circuit from the assignment, with inputs at wires 0 through 5.
private def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [1, 14]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135063

theorem PEqualNP.Outside.L_meta_135063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3743879853562414148 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_135063.witness (by decide +kernel)
