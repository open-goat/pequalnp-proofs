import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135342_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135342_aux

theorem PEqualNP.Outside.L_meta_135342 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7369277444487948810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135342_aux.witness (by decide +kernel)
