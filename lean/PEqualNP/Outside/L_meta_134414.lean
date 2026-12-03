import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134414_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [12, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134414_aux

theorem PEqualNP.Outside.L_meta_134414 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3690418486081748992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134414_aux.witness (by decide +kernel)
