import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135324_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135324_aux

theorem PEqualNP.Outside.L_meta_135324 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1238505345369811456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135324_aux.witness (by decide +kernel)
