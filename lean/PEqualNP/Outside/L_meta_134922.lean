import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134922_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.and, [15, 7]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134922_aux

theorem PEqualNP.Outside.L_meta_134922 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746994865358897322 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134922_aux.witness (by decide +kernel)
