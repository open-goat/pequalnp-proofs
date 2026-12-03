import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135521_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [11, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135521_aux

theorem PEqualNP.Outside.L_meta_135521 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363896274797474602 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135521_aux.witness (by decide +kernel)
