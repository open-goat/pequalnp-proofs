import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134855_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134855_aux

theorem PEqualNP.Outside.L_meta_134855 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19215357524772872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134855_aux.witness (by decide +kernel)
