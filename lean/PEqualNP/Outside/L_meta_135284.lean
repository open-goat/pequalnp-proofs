import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [17, 12]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135284_aux

theorem PEqualNP.Outside.L_meta_135284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845691339592091648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135284_aux.witness (by decide +kernel)
