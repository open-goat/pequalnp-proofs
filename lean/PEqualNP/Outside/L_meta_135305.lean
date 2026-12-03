import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135305_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135305_aux

theorem PEqualNP.Outside.L_meta_135305 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444623132825223939 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135305_aux.witness (by decide +kernel)
