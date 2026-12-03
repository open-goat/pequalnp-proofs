import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135618_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135618_aux

theorem PEqualNP.Outside.L_meta_135618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16205640308617248529 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135618_aux.witness (by decide +kernel)
