import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134888_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [14, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134888_aux

theorem PEqualNP.Outside.L_meta_134888 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15602960164372673331 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134888_aux.witness (by decide +kernel)
