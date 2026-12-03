import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134049_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134049_aux

theorem PEqualNP.Outside.L_meta_134049 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493489867418767104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134049_aux.witness (by decide +kernel)
