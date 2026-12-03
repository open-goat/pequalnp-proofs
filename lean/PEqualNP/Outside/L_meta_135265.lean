import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135265_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135265_aux

theorem PEqualNP.Outside.L_meta_135265 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757448238467360938 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135265_aux.witness (by decide +kernel)
