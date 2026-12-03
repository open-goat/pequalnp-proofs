import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135079_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [11, 11]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135079_aux

theorem PEqualNP.Outside.L_meta_135079 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16107369846257213376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135079_aux.witness (by decide +kernel)
