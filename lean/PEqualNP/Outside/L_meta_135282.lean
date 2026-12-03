import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135282_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135282_aux

theorem PEqualNP.Outside.L_meta_135282 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10376217580938408674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135282_aux.witness (by decide +kernel)
