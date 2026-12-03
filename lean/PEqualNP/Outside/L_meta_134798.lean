import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134798_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134798_aux

theorem PEqualNP.Outside.L_meta_134798 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422762110205631965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134798_aux.witness (by decide +kernel)
