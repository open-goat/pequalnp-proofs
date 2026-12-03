import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134230_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [10, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134230_aux

theorem PEqualNP.Outside.L_meta_134230 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4677598348574769344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134230_aux.witness (by decide +kernel)
