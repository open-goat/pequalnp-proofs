import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132526_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132526_aux

theorem PEqualNP.Outside.L_meta_132526 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18325422109541531733 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132526_aux.witness (by decide +kernel)
