import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135207_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135207_aux

theorem PEqualNP.Outside.L_meta_135207 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13895235211606493774 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135207_aux.witness (by decide +kernel)
