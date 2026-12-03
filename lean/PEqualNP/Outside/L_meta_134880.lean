import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134880_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134880_aux

theorem PEqualNP.Outside.L_meta_134880 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15343218574108808396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134880_aux.witness (by decide +kernel)
