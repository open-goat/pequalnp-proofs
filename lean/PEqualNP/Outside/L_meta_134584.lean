import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134584_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134584_aux

theorem PEqualNP.Outside.L_meta_134584 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787251290614528204 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134584_aux.witness (by decide +kernel)
