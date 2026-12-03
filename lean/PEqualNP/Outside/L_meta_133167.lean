import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133167_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [16, 13]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133167_aux

theorem PEqualNP.Outside.L_meta_133167 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6913975405856751520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133167_aux.witness (by decide +kernel)
