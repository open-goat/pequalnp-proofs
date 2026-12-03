import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134892_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [13, 3]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134892_aux

theorem PEqualNP.Outside.L_meta_134892 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13524046953533406988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134892_aux.witness (by decide +kernel)
