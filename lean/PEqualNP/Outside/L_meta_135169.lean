import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135169_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135169_aux

theorem PEqualNP.Outside.L_meta_135169 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1147872470886973166 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135169_aux.witness (by decide +kernel)
