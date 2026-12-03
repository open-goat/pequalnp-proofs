import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134914_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134914_aux

theorem PEqualNP.Outside.L_meta_134914 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14631175713499818 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134914_aux.witness (by decide +kernel)
