import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133099_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133099_aux

theorem PEqualNP.Outside.L_meta_133099 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756851035931301120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133099_aux.witness (by decide +kernel)
