import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135107_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135107_aux

theorem PEqualNP.Outside.L_meta_135107 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17366425521193352204 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135107_aux.witness (by decide +kernel)
