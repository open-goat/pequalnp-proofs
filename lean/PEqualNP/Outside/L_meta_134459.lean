import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134459_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.and, [14, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134459_aux

theorem PEqualNP.Outside.L_meta_134459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (939244102661736584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134459_aux.witness (by decide +kernel)
