import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135345_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135345_aux

theorem PEqualNP.Outside.L_meta_135345 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2239395949734504960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135345_aux.witness (by decide +kernel)
