import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135157_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135157_aux

theorem PEqualNP.Outside.L_meta_135157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18301782259961172479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135157_aux.witness (by decide +kernel)
