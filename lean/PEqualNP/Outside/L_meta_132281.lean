import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132281_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132281_aux

theorem PEqualNP.Outside.L_meta_132281 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259495391869556160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132281_aux.witness (by decide +kernel)
