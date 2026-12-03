import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132180_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [6, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132180_aux

theorem PEqualNP.Outside.L_meta_132180 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3381676586148962464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132180_aux.witness (by decide +kernel)
