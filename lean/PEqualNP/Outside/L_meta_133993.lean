import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133993_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133993_aux

theorem PEqualNP.Outside.L_meta_133993 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12253907560835239116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133993_aux.witness (by decide +kernel)
