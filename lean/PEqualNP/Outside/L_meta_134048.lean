import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134048_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134048_aux

theorem PEqualNP.Outside.L_meta_134048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18052918358810054963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134048_aux.witness (by decide +kernel)
