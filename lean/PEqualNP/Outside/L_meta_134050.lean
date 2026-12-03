import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134050_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134050_aux

theorem PEqualNP.Outside.L_meta_134050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14982596203045216085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134050_aux.witness (by decide +kernel)
