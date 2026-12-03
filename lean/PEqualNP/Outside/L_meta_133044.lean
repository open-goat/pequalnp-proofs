import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133044_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [13, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133044_aux

theorem PEqualNP.Outside.L_meta_133044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378627493546164292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133044_aux.witness (by decide +kernel)
