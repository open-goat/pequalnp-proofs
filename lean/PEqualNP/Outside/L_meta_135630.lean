import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135630_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135630_aux

theorem PEqualNP.Outside.L_meta_135630 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422801799990607071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135630_aux.witness (by decide +kernel)
