import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134562_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [13, 3]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134562_aux

theorem PEqualNP.Outside.L_meta_134562 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69993437034228232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134562_aux.witness (by decide +kernel)
