import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132387_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132387_aux

theorem PEqualNP.Outside.L_meta_132387 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9835992940307498055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132387_aux.witness (by decide +kernel)
