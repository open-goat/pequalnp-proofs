import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134480_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134480_aux

theorem PEqualNP.Outside.L_meta_134480 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18264067929056411907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134480_aux.witness (by decide +kernel)
