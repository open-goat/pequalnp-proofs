import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134503_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.and, [14, 3]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134503_aux

theorem PEqualNP.Outside.L_meta_134503 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17655649892062689288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134503_aux.witness (by decide +kernel)
