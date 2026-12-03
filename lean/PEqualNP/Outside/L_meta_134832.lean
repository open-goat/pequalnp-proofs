import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134832_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134832_aux

theorem PEqualNP.Outside.L_meta_134832 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630677837175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134832_aux.witness (by decide +kernel)
