import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134609_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134609_aux

theorem PEqualNP.Outside.L_meta_134609 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17650949189765922816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134609_aux.witness (by decide +kernel)
