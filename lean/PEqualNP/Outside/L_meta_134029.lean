import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134029_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134029_aux

theorem PEqualNP.Outside.L_meta_134029 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16207576410076782815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134029_aux.witness (by decide +kernel)
