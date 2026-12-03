import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135239_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135239_aux

theorem PEqualNP.Outside.L_meta_135239 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17543547462323539727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135239_aux.witness (by decide +kernel)
