import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135323_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135323_aux

theorem PEqualNP.Outside.L_meta_135323 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940276255592786483 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135323_aux.witness (by decide +kernel)
