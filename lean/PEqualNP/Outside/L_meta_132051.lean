import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132051_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132051_aux

theorem PEqualNP.Outside.L_meta_132051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192543991393705008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132051_aux.witness (by decide +kernel)
