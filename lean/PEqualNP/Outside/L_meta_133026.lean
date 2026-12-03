import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133026_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [15, 13]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_133026_aux

theorem PEqualNP.Outside.L_meta_133026 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15852908770966547114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133026_aux.witness (by decide +kernel)
