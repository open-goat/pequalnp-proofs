import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135313_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [15, 7]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135313_aux

theorem PEqualNP.Outside.L_meta_135313 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655115780491642325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135313_aux.witness (by decide +kernel)
