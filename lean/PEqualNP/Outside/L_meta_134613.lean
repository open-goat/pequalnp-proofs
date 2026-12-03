import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134613_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [13, 1]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134613_aux

theorem PEqualNP.Outside.L_meta_134613 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18196864293968822016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134613_aux.witness (by decide +kernel)
