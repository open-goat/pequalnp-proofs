import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134302_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134302_aux

theorem PEqualNP.Outside.L_meta_134302 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16207059829665807291 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134302_aux.witness (by decide +kernel)
