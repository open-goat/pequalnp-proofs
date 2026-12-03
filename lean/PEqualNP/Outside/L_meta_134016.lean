import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134016_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [11, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134016_aux

theorem PEqualNP.Outside.L_meta_134016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423077927378807488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134016_aux.witness (by decide +kernel)
