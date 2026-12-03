import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134806_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134806_aux

theorem PEqualNP.Outside.L_meta_134806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427584718317004711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134806_aux.witness (by decide +kernel)
