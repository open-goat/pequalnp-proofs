import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135254_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135254_aux

theorem PEqualNP.Outside.L_meta_135254 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (359730495157370618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135254_aux.witness (by decide +kernel)
