import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134007_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 2]⟩,
    ⟨.or, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134007_aux

theorem PEqualNP.Outside.L_meta_134007 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259629878041366655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134007_aux.witness (by decide +kernel)
