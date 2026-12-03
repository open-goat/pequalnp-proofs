import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135260_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [13, 4]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [17, 12]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135260_aux

theorem PEqualNP.Outside.L_meta_135260 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422800004699868287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135260_aux.witness (by decide +kernel)
