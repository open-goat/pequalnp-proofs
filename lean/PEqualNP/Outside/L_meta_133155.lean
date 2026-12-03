import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133155_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133155_aux

theorem PEqualNP.Outside.L_meta_133155 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18435462894005234451 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133155_aux.witness (by decide +kernel)
