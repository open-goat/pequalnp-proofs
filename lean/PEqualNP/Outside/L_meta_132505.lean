import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132505_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132505_aux

theorem PEqualNP.Outside.L_meta_132505 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5791418353616666624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132505_aux.witness (by decide +kernel)
