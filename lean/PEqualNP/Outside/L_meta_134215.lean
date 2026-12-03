import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134215_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134215_aux

theorem PEqualNP.Outside.L_meta_134215 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361939663792768295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134215_aux.witness (by decide +kernel)
