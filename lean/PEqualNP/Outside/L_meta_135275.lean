import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135275_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [16, 12]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135275_aux

theorem PEqualNP.Outside.L_meta_135275 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11548548101331926895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135275_aux.witness (by decide +kernel)
