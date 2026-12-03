import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133037_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133037_aux

theorem PEqualNP.Outside.L_meta_133037 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (592224382281602544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133037_aux.witness (by decide +kernel)
