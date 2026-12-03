import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134473_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 3]⟩,
    ⟨.and, [13, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134473_aux

theorem PEqualNP.Outside.L_meta_134473 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14705040441679740510 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134473_aux.witness (by decide +kernel)
