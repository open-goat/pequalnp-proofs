import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135616_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135616_aux

theorem PEqualNP.Outside.L_meta_135616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428712774447939391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135616_aux.witness (by decide +kernel)
