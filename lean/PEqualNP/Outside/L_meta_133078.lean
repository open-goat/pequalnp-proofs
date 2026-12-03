import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133078_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133078_aux

theorem PEqualNP.Outside.L_meta_133078 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297819445367079183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133078_aux.witness (by decide +kernel)
