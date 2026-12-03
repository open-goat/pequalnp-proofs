import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135242_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [3, 15]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135242_aux

theorem PEqualNP.Outside.L_meta_135242 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15981269362166264000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135242_aux.witness (by decide +kernel)
