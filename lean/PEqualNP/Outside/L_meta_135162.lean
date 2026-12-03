import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135162_aux

theorem PEqualNP.Outside.L_meta_135162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432294953234967179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135162_aux.witness (by decide +kernel)
