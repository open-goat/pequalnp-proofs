import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134895_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134895_aux

theorem PEqualNP.Outside.L_meta_134895 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12628004362069737408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134895_aux.witness (by decide +kernel)
