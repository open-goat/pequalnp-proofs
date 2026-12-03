import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135270_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.and, [16, 13]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135270_aux

theorem PEqualNP.Outside.L_meta_135270 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18100805808215358156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135270_aux.witness (by decide +kernel)
