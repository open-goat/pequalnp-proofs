import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134035_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134035_aux

theorem PEqualNP.Outside.L_meta_134035 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (935623303773057136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134035_aux.witness (by decide +kernel)
