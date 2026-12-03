import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132417_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132417_aux

theorem PEqualNP.Outside.L_meta_132417 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13378147201069922544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132417_aux.witness (by decide +kernel)
