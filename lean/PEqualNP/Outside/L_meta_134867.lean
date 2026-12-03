import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134867_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134867_aux

theorem PEqualNP.Outside.L_meta_134867 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422779775142646675 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134867_aux.witness (by decide +kernel)
