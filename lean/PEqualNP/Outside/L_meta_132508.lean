import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132508_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.and, [14, 3]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132508_aux

theorem PEqualNP.Outside.L_meta_132508 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1113515493186338880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132508_aux.witness (by decide +kernel)
