import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133166_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133166_aux

theorem PEqualNP.Outside.L_meta_133166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18367070050669880805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133166_aux.witness (by decide +kernel)
