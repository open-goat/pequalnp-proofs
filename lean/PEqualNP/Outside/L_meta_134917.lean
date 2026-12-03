import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134917_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134917_aux

theorem PEqualNP.Outside.L_meta_134917 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401651233516342366 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134917_aux.witness (by decide +kernel)
