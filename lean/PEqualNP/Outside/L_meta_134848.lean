import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134848_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134848_aux

theorem PEqualNP.Outside.L_meta_134848 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17699362593879149583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134848_aux.witness (by decide +kernel)
