import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133106_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133106_aux

theorem PEqualNP.Outside.L_meta_133106 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216213932329078286 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133106_aux.witness (by decide +kernel)
