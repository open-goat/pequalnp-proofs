import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134014_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [16, 10]⟩,
    ⟨.or, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134014_aux

theorem PEqualNP.Outside.L_meta_134014 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723904792620690560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134014_aux.witness (by decide +kernel)
