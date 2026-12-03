import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134024_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134024_aux

theorem PEqualNP.Outside.L_meta_134024 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14901296511454808584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134024_aux.witness (by decide +kernel)
