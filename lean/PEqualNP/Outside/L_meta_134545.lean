import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134545_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [9, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134545_aux

theorem PEqualNP.Outside.L_meta_134545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15986371072644262538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134545_aux.witness (by decide +kernel)
