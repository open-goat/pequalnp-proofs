import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 14]⟩,
    ⟨.and, [12, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132109_aux

theorem PEqualNP.Outside.L_meta_132109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422801668847568642 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132109_aux.witness (by decide +kernel)
