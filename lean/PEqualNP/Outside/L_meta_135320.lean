import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135320_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135320_aux

theorem PEqualNP.Outside.L_meta_135320 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17728146186700289911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135320_aux.witness (by decide +kernel)
