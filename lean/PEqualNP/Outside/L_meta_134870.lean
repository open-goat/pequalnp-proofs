import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134870_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.or, [16, 13]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134870_aux

theorem PEqualNP.Outside.L_meta_134870 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3732639434245197760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134870_aux.witness (by decide +kernel)
