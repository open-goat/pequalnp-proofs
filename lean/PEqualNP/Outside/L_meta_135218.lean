import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135218_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 5]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135218_aux

theorem PEqualNP.Outside.L_meta_135218 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14898153658524995985 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135218_aux.witness (by decide +kernel)
