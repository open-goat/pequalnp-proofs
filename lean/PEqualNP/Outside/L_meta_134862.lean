import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134862_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.and, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134862_aux

theorem PEqualNP.Outside.L_meta_134862 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216251139563997096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134862_aux.witness (by decide +kernel)
