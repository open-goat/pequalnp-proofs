import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134630_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134630_aux

theorem PEqualNP.Outside.L_meta_134630 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770217273939986440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134630_aux.witness (by decide +kernel)
