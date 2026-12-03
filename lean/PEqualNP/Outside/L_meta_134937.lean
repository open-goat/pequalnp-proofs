import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134937_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134937_aux

theorem PEqualNP.Outside.L_meta_134937 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217019416653620804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134937_aux.witness (by decide +kernel)
