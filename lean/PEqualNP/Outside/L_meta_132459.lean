import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132459_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [16, 8]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132459_aux

theorem PEqualNP.Outside.L_meta_132459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13776665212057848836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132459_aux.witness (by decide +kernel)
