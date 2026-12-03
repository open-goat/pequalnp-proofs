import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135574_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135574_aux

theorem PEqualNP.Outside.L_meta_135574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787372638003326464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135574_aux.witness (by decide +kernel)
