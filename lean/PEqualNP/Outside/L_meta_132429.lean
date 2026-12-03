import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132429_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132429_aux

theorem PEqualNP.Outside.L_meta_132429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9198721709308905480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132429_aux.witness (by decide +kernel)
