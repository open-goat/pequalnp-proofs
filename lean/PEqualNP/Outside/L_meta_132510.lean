import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132510_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132510_aux

theorem PEqualNP.Outside.L_meta_132510 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082702519791234871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132510_aux.witness (by decide +kernel)
