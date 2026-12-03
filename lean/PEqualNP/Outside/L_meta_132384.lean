import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132384_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132384_aux

theorem PEqualNP.Outside.L_meta_132384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3471990319890493440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132384_aux.witness (by decide +kernel)
