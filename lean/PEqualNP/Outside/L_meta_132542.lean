import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132542_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 13]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132542_aux

theorem PEqualNP.Outside.L_meta_132542 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441945701870007043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132542_aux.witness (by decide +kernel)
