import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134876_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [13, 5]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134876_aux

theorem PEqualNP.Outside.L_meta_134876 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379188982070103240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134876_aux.witness (by decide +kernel)
