import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135237_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135237_aux

theorem PEqualNP.Outside.L_meta_135237 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (537903576792572450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135237_aux.witness (by decide +kernel)
