import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134464_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134464_aux

theorem PEqualNP.Outside.L_meta_134464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446622654976284037 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134464_aux.witness (by decide +kernel)
