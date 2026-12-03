import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135232_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [7, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135232_aux

theorem PEqualNP.Outside.L_meta_135232 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442443816562595920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135232_aux.witness (by decide +kernel)
