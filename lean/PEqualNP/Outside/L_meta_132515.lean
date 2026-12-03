import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132515_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [13, 6]⟩,
    ⟨.or, [14, 0]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132515_aux

theorem PEqualNP.Outside.L_meta_132515 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838957879635978922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132515_aux.witness (by decide +kernel)
