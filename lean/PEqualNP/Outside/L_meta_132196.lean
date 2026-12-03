import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132196_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132196_aux

theorem PEqualNP.Outside.L_meta_132196 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11569641956229451535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132196_aux.witness (by decide +kernel)
