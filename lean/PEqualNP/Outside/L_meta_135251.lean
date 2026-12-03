import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135251_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135251_aux

theorem PEqualNP.Outside.L_meta_135251 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3892859327933512362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135251_aux.witness (by decide +kernel)
