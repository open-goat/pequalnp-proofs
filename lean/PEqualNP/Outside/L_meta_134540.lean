import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134540_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134540_aux

theorem PEqualNP.Outside.L_meta_134540 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766965490639183647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134540_aux.witness (by decide +kernel)
