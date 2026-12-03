import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133984_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [16, 10]⟩,
    ⟨.or, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133984_aux

theorem PEqualNP.Outside.L_meta_133984 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15620885665649044031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133984_aux.witness (by decide +kernel)
