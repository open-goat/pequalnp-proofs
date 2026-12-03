import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134110_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134110_aux

theorem PEqualNP.Outside.L_meta_134110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3612725460198420640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134110_aux.witness (by decide +kernel)
