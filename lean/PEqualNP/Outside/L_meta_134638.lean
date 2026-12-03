import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134638_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 5]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [14, 4]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134638_aux

theorem PEqualNP.Outside.L_meta_134638 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17939931335593754624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134638_aux.witness (by decide +kernel)
