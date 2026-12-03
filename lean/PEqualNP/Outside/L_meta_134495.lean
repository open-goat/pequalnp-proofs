import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134495_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [8, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134495_aux

theorem PEqualNP.Outside.L_meta_134495 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608401093664190368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134495_aux.witness (by decide +kernel)
