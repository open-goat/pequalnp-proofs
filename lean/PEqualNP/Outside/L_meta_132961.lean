import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132961_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 13]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132961_aux

theorem PEqualNP.Outside.L_meta_132961 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47294169916114380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132961_aux.witness (by decide +kernel)
