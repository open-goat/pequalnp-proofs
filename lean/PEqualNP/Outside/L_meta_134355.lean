import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134355

open PEqualNP.CircuitLowerBounds

private def circuit134355 : Circuit :=
  ⟨[⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.or, [1, 9]⟩,
    ⟨GateOp.not, [11]⟩, ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134355

theorem PEqualNP.Outside.L_meta_134355 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18066974518155461009 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_134355.circuit134355 (by decide +kernel)
