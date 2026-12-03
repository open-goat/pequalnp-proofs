import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134530_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134530_aux

theorem PEqualNP.Outside.L_meta_134530 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1233704800588844234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134530_aux.witness (by decide +kernel)
