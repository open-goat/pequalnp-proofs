import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135244_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.and, [16, 8]⟩,
    ⟨.or, [12, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135244_aux

theorem PEqualNP.Outside.L_meta_135244 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16095828092831989332 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135244_aux.witness (by decide +kernel)
