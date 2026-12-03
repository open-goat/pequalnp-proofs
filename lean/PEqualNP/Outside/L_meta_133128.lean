import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133128_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [16, 12]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133128_aux

theorem PEqualNP.Outside.L_meta_133128 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13524797858418567934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133128_aux.witness (by decide +kernel)
