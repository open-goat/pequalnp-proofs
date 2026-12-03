import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135580_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135580_aux

theorem PEqualNP.Outside.L_meta_135580 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557427859780205736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135580_aux.witness (by decide +kernel)
