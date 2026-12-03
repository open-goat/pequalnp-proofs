import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135221_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135221_aux

theorem PEqualNP.Outside.L_meta_135221 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738250288487008285 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135221_aux.witness (by decide +kernel)
