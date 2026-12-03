import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134939_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134939_aux

theorem PEqualNP.Outside.L_meta_134939 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423055661911889795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134939_aux.witness (by decide +kernel)
