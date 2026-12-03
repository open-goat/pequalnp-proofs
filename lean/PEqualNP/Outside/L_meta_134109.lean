import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134109_aux

theorem PEqualNP.Outside.L_meta_134109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9814150044254797173 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134109_aux.witness (by decide +kernel)
