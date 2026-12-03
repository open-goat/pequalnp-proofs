import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132512_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132512_aux

theorem PEqualNP.Outside.L_meta_132512 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229458630327688202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132512_aux.witness (by decide +kernel)
