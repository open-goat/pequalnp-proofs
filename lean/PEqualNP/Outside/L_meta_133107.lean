import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133107_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133107_aux

theorem PEqualNP.Outside.L_meta_133107 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17546304932527796304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133107_aux.witness (by decide +kernel)
