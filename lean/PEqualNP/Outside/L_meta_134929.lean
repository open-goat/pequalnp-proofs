import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134929_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134929_aux

theorem PEqualNP.Outside.L_meta_134929 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17577816542532378879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134929_aux.witness (by decide +kernel)
