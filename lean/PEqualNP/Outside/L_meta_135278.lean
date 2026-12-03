import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135278_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [13, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135278_aux

theorem PEqualNP.Outside.L_meta_135278 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18223832435505299387 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135278_aux.witness (by decide +kernel)
