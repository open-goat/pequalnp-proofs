import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134476_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134476_aux

theorem PEqualNP.Outside.L_meta_134476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899994506285862538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134476_aux.witness (by decide +kernel)
