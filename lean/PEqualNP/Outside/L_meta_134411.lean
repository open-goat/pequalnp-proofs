import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134411_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134411_aux

theorem PEqualNP.Outside.L_meta_134411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3743337923140849162 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134411_aux.witness (by decide +kernel)
