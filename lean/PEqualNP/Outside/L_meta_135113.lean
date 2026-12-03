import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 13]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135113_aux

theorem PEqualNP.Outside.L_meta_135113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17872807924793673757 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135113_aux.witness (by decide +kernel)
