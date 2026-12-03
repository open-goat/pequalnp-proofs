import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134506_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134506_aux

theorem PEqualNP.Outside.L_meta_134506 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6340892350032706288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134506_aux.witness (by decide +kernel)
