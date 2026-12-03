import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134868_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134868_aux

theorem PEqualNP.Outside.L_meta_134868 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226080950480076014 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134868_aux.witness (by decide +kernel)
