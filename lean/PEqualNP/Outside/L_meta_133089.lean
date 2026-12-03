import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133089_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [12, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133089_aux

theorem PEqualNP.Outside.L_meta_133089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5909389354190567432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133089_aux.witness (by decide +kernel)
