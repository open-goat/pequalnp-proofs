import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133043_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133043_aux

theorem PEqualNP.Outside.L_meta_133043 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441379490621812991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133043_aux.witness (by decide +kernel)
