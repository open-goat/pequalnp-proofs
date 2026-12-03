import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132484_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132484_aux

theorem PEqualNP.Outside.L_meta_132484 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220395786407169160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132484_aux.witness (by decide +kernel)
