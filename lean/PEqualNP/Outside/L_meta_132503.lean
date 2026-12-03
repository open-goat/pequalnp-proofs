import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132503_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132503_aux

theorem PEqualNP.Outside.L_meta_132503 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (273689699087604820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132503_aux.witness (by decide +kernel)
