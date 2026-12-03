import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134642_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134642_aux

theorem PEqualNP.Outside.L_meta_134642 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17320667557012655694 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134642_aux.witness (by decide +kernel)
