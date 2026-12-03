import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134606

open PEqualNP.CircuitLowerBounds

-- The first six wires are the inputs; each listed gate appends one wire.
def circ : Circuit :=
  ⟨[⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [7, 15]⟩,
    ⟨GateOp.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134606

theorem PEqualNP.Outside.L_meta_134606 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15985808335147412128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_134606.circ (by decide +kernel)
