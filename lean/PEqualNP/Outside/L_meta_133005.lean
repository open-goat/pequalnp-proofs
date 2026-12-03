import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133005_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133005_aux

theorem PEqualNP.Outside.L_meta_133005 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (909824916514187424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133005_aux.witness (by decide +kernel)
