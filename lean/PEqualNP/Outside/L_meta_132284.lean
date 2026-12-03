import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132284_aux

theorem PEqualNP.Outside.L_meta_132284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361764884972452410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132284_aux.witness (by decide +kernel)
