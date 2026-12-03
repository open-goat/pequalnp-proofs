import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134020_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134020_aux

theorem PEqualNP.Outside.L_meta_134020 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3478168987628793068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134020_aux.witness (by decide +kernel)
