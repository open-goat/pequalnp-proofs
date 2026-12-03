import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134854_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [12, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134854_aux

theorem PEqualNP.Outside.L_meta_134854 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18155119439324095989 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134854_aux.witness (by decide +kernel)
