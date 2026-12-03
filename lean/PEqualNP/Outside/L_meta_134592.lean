import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134592_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [14, 2]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134592_aux

theorem PEqualNP.Outside.L_meta_134592 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13849680682902286576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134592_aux.witness (by decide +kernel)
