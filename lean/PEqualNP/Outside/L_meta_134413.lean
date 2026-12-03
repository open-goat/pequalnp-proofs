import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134413_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134413_aux

theorem PEqualNP.Outside.L_meta_134413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15128647504218783744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134413_aux.witness (by decide +kernel)
