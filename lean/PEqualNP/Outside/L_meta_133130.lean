import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133130_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.or, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133130_aux

theorem PEqualNP.Outside.L_meta_133130 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321846745091865852 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133130_aux.witness (by decide +kernel)
