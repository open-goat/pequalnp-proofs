import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135317_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135317_aux

theorem PEqualNP.Outside.L_meta_135317 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422695044280127239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135317_aux.witness (by decide +kernel)
