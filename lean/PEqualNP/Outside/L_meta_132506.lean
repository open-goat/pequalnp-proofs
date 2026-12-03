import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132506_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.and, [11, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132506_aux

theorem PEqualNP.Outside.L_meta_132506 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617009525740600048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132506_aux.witness (by decide +kernel)
