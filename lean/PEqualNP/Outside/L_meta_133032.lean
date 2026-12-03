import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133032_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133032_aux

theorem PEqualNP.Outside.L_meta_133032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13825411971553243376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133032_aux.witness (by decide +kernel)
