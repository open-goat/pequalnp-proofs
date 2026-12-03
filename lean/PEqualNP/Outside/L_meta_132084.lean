import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132084_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.or, [16, 11]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132084_aux

theorem PEqualNP.Outside.L_meta_132084 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987941995098395840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132084_aux.witness (by decide +kernel)
