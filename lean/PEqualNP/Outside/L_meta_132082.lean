import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132082_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [13, 1]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [12, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132082_aux

theorem PEqualNP.Outside.L_meta_132082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230563530017315217 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132082_aux.witness (by decide +kernel)
