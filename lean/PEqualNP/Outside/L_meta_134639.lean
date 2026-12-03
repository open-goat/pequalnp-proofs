import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134639_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.not, [17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134639_aux

theorem PEqualNP.Outside.L_meta_134639 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17155159940799618911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134639_aux.witness (by decide +kernel)
