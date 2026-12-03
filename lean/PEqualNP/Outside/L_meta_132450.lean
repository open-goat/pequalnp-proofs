import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132450_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132450_aux

theorem PEqualNP.Outside.L_meta_132450 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872211190773899146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132450_aux.witness (by decide +kernel)
