import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134850_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134850_aux

theorem PEqualNP.Outside.L_meta_134850 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217261379211440947 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134850_aux.witness (by decide +kernel)
