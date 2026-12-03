import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133148_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [17, 7]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133148_aux

theorem PEqualNP.Outside.L_meta_133148 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6661765528999362560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133148_aux.witness (by decide +kernel)
