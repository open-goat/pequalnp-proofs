import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134620_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [15, 3]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134620_aux

theorem PEqualNP.Outside.L_meta_134620 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (345926978232974016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134620_aux.witness (by decide +kernel)
