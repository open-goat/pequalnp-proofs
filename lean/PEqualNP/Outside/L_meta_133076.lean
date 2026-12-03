import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133076_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [12, 3]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [15, 4]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133076_aux

theorem PEqualNP.Outside.L_meta_133076 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1297017923976675328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133076_aux.witness (by decide +kernel)
