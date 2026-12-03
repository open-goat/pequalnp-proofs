import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133141_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133141_aux

theorem PEqualNP.Outside.L_meta_133141 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12298767686512218399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133141_aux.witness (by decide +kernel)
