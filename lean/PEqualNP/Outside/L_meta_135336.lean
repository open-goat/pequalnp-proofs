import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135336_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135336_aux

theorem PEqualNP.Outside.L_meta_135336 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230027982935616170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135336_aux.witness (by decide +kernel)
