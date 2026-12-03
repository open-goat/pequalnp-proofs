import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133008_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_133008_aux

theorem PEqualNP.Outside.L_meta_133008 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13883471389436609283 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133008_aux.witness (by decide +kernel)
