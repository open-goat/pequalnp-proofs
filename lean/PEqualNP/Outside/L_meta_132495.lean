import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132495_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132495_aux

theorem PEqualNP.Outside.L_meta_132495 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221781836770839620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132495_aux.witness (by decide +kernel)
