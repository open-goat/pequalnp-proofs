import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132018_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132018_aux

theorem PEqualNP.Outside.L_meta_132018 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374957470616319606 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132018_aux.witness (by decide +kernel)
