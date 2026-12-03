import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133158_aux

theorem PEqualNP.Outside.L_meta_133158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398871632446729725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133158_aux.witness (by decide +kernel)
