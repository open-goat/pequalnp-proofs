import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134111_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134111_aux

theorem PEqualNP.Outside.L_meta_134111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574252140304008174 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134111_aux.witness (by decide +kernel)
