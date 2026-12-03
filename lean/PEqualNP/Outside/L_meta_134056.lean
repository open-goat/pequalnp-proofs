import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134056_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134056_aux

theorem PEqualNP.Outside.L_meta_134056 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17334914470068342015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134056_aux.witness (by decide +kernel)
