import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132466_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [14, 0]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132466_aux

theorem PEqualNP.Outside.L_meta_132466 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700743158569535626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132466_aux.witness (by decide +kernel)
