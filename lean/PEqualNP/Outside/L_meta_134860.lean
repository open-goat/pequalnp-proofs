import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134860_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [11, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134860_aux

theorem PEqualNP.Outside.L_meta_134860 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974340718572845875 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134860_aux.witness (by decide +kernel)
