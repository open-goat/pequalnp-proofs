import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135331_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 11]⟩,
    ⟨.or, [10, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135331_aux

theorem PEqualNP.Outside.L_meta_135331 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974468737528072408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135331_aux.witness (by decide +kernel)
