import Mathlib
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134618

open PEqualNP.CircuitLowerBounds

private def witnessCircuit : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.and, [4, 14]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [10, 16]⟩,
    ⟨GateOp.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134618

theorem PEqualNP.Outside.L_meta_134618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725376032606456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  apply PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_134618.witnessCircuit
  decide +kernel
