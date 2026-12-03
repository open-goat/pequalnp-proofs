import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135263_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.or, [15, 5]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.or, [17, 12]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135263_aux

theorem PEqualNP.Outside.L_meta_135263 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13836732851019629824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135263_aux.witness (by decide +kernel)
