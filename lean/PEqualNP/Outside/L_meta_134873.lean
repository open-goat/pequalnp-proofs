import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134873_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 9]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134873_aux

theorem PEqualNP.Outside.L_meta_134873 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18080825435498936458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134873_aux.witness (by decide +kernel)
