import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134878_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134878_aux

theorem PEqualNP.Outside.L_meta_134878 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12442509677434821904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134878_aux.witness (by decide +kernel)
