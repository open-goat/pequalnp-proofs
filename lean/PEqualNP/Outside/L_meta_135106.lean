import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135106_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135106_aux

theorem PEqualNP.Outside.L_meta_135106 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18081982336735392546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135106_aux.witness (by decide +kernel)
