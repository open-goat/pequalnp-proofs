import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135622_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [13, 2]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.or, [12, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_135622_aux

theorem PEqualNP.Outside.L_meta_135622 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17470151742283841535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135622_aux.witness (by decide +kernel)
