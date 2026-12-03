import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135316_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [7, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135316_aux

theorem PEqualNP.Outside.L_meta_135316 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17853892648067137536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135316_aux.witness (by decide +kernel)
