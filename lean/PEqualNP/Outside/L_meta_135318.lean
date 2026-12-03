import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135318_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.and, [15, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135318_aux

theorem PEqualNP.Outside.L_meta_135318 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17834403540281788279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135318_aux.witness (by decide +kernel)
