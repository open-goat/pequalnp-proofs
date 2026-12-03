import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135302_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135302_aux

theorem PEqualNP.Outside.L_meta_135302 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18211989673870225408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135302_aux.witness (by decide +kernel)
