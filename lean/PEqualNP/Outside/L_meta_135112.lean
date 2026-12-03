import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135112_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135112_aux

theorem PEqualNP.Outside.L_meta_135112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17169391858947697327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135112_aux.witness (by decide +kernel)
