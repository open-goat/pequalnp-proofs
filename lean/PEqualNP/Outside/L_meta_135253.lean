import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135253_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135253_aux

theorem PEqualNP.Outside.L_meta_135253 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11854881667339452467 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135253_aux.witness (by decide +kernel)
