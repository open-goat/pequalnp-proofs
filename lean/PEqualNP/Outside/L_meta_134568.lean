import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134568_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.and, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134568_aux

theorem PEqualNP.Outside.L_meta_134568 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18021745560734403596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134568_aux.witness (by decide +kernel)
