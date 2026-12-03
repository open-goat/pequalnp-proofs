import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135076_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.and, [16, 10]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135076_aux

theorem PEqualNP.Outside.L_meta_135076 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557548265943251506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135076_aux.witness (by decide +kernel)
