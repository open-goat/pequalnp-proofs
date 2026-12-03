import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134491_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134491_aux

theorem PEqualNP.Outside.L_meta_134491 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684788551812120236 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134491_aux.witness (by decide +kernel)
