import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134054_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134054_aux

theorem PEqualNP.Outside.L_meta_134054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13744699067621376000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134054_aux.witness (by decide +kernel)
