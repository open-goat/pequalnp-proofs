import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132460_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132460_aux

theorem PEqualNP.Outside.L_meta_132460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17164250328398626837 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132460_aux.witness (by decide +kernel)
