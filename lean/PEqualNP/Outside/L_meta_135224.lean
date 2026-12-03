import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135224_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [10, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135224_aux

theorem PEqualNP.Outside.L_meta_135224 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1150681494470568584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135224_aux.witness (by decide +kernel)
