import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134797_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.and, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134797_aux

theorem PEqualNP.Outside.L_meta_134797 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18412972578450179515 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134797_aux.witness (by decide +kernel)
