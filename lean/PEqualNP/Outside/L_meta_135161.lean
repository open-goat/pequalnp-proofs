import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135161_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135161_aux

theorem PEqualNP.Outside.L_meta_135161 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081164150510387438 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135161_aux.witness (by decide +kernel)
