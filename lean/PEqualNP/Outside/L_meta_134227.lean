import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134227_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134227_aux

theorem PEqualNP.Outside.L_meta_134227 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445903247153549263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134227_aux.witness (by decide +kernel)
