import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135299_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [12, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135299_aux

theorem PEqualNP.Outside.L_meta_135299 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738289955822759333 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135299_aux.witness (by decide +kernel)
