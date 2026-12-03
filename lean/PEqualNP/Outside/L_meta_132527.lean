import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132527_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132527_aux

theorem PEqualNP.Outside.L_meta_132527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5620576912763014304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132527_aux.witness (by decide +kernel)
