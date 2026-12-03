import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134619_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134619_aux

theorem PEqualNP.Outside.L_meta_134619 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5782726705859570344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134619_aux.witness (by decide +kernel)
