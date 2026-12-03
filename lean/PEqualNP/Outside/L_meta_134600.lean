import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134600_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [16, 14]⟩,
    ⟨.and, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134600_aux

theorem PEqualNP.Outside.L_meta_134600 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838300992604584880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134600_aux.witness (by decide +kernel)
