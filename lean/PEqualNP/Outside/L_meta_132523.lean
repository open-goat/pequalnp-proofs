import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132523_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [14, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132523_aux

theorem PEqualNP.Outside.L_meta_132523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17822986007525977668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132523_aux.witness (by decide +kernel)
