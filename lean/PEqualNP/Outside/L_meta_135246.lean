import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135246_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135246_aux

theorem PEqualNP.Outside.L_meta_135246 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12804209489667816703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135246_aux.witness (by decide +kernel)
