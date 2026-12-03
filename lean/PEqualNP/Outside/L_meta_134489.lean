import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134489_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134489_aux

theorem PEqualNP.Outside.L_meta_134489 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433139275189911586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134489_aux.witness (by decide +kernel)
