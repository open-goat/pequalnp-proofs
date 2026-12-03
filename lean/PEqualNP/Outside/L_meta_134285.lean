import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134285_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134285_aux

theorem PEqualNP.Outside.L_meta_134285 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17538986235297988590 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134285_aux.witness (by decide +kernel)
