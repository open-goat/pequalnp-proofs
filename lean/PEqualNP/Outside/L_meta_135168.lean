import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135168_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135168_aux

theorem PEqualNP.Outside.L_meta_135168 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8357081088899678208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135168_aux.witness (by decide +kernel)
