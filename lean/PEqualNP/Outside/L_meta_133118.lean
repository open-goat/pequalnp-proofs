import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133118_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133118_aux

theorem PEqualNP.Outside.L_meta_133118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422812859466577933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133118_aux.witness (by decide +kernel)
