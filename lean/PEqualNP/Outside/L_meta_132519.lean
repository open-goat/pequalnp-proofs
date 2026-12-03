import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132519_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132519_aux

theorem PEqualNP.Outside.L_meta_132519 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14736002833578996735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132519_aux.witness (by decide +kernel)
