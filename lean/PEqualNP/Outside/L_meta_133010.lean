import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133010_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 10]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133010_aux

theorem PEqualNP.Outside.L_meta_133010 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229572937395735564 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133010_aux.witness (by decide +kernel)
