import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133122_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133122_aux

theorem PEqualNP.Outside.L_meta_133122 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9274020915433107682 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133122_aux.witness (by decide +kernel)
