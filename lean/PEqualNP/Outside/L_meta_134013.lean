import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134013_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134013_aux

theorem PEqualNP.Outside.L_meta_134013 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17364813627211382984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134013_aux.witness (by decide +kernel)
