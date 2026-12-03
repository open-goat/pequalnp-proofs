import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133110_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.and, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133110_aux

theorem PEqualNP.Outside.L_meta_133110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489406709662347492 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133110_aux.witness (by decide +kernel)
