import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134621_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134621_aux

theorem PEqualNP.Outside.L_meta_134621 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1076057726200553472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134621_aux.witness (by decide +kernel)
