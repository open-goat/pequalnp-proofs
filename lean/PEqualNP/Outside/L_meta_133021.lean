import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133021_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 2]⟩,
    ⟨.or, [14, 6]⟩,
    ⟨.or, [15, 12]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_133021_aux

theorem PEqualNP.Outside.L_meta_133021 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410557496763117680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133021_aux.witness (by decide +kernel)
