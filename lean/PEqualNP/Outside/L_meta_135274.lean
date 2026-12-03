import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135274_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135274_aux

theorem PEqualNP.Outside.L_meta_135274 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13802476281113886270 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135274_aux.witness (by decide +kernel)
