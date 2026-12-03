import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134633_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.or, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134633_aux

theorem PEqualNP.Outside.L_meta_134633 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927554084296163461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134633_aux.witness (by decide +kernel)
