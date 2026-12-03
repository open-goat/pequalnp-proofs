import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134881_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134881_aux

theorem PEqualNP.Outside.L_meta_134881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4391022833654876160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134881_aux.witness (by decide +kernel)
