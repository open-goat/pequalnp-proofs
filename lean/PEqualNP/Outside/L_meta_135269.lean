import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135269_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135269_aux

theorem PEqualNP.Outside.L_meta_135269 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506381196997232580 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135269_aux.witness (by decide +kernel)
