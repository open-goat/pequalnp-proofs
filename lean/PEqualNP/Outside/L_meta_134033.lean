import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134033_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134033_aux

theorem PEqualNP.Outside.L_meta_134033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6512188484204096748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134033_aux.witness (by decide +kernel)
