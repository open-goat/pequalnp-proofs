import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134022_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [14, 2]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134022_aux

theorem PEqualNP.Outside.L_meta_134022 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361936205276580877 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134022_aux.witness (by decide +kernel)
