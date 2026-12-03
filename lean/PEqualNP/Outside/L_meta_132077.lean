import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132077_aux

theorem PEqualNP.Outside.L_meta_132077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8568941377933606600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132077_aux.witness (by decide +kernel)
