import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133994_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133994_aux

theorem PEqualNP.Outside.L_meta_133994 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12322846724640902094 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133994_aux.witness (by decide +kernel)
