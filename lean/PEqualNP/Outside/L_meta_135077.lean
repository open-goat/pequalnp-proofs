import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [14, 3]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [13, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135077_aux

theorem PEqualNP.Outside.L_meta_135077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014586156669928363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135077_aux.witness (by decide +kernel)
