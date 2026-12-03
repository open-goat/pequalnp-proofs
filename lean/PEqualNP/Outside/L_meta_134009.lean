import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134009_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134009_aux

theorem PEqualNP.Outside.L_meta_134009 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14450292002162078467 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134009_aux.witness (by decide +kernel)
