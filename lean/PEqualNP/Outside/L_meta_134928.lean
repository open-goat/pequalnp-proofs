import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134928_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134928_aux

theorem PEqualNP.Outside.L_meta_134928 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14978426294186082128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134928_aux.witness (by decide +kernel)
