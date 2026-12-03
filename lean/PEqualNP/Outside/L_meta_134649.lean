import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134649_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134649_aux

theorem PEqualNP.Outside.L_meta_134649 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225219967706517651 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134649_aux.witness (by decide +kernel)
