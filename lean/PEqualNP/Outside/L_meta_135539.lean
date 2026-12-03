import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135539_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135539_aux

theorem PEqualNP.Outside.L_meta_135539 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12387717997602062528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135539_aux.witness (by decide +kernel)
