import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132513_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [1, 14]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132513_aux

theorem PEqualNP.Outside.L_meta_132513 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3477958469200642048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132513_aux.witness (by decide +kernel)
