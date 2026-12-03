import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134564_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 9]⟩,
    ⟨.or, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134564_aux

theorem PEqualNP.Outside.L_meta_134564 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2251331408846804476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134564_aux.witness (by decide +kernel)
