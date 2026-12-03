import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134646_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 10]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134646_aux

theorem PEqualNP.Outside.L_meta_134646 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (235932612437671930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134646_aux.witness (by decide +kernel)
