import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135506_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135506_aux

theorem PEqualNP.Outside.L_meta_135506 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427882045518677 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135506_aux.witness (by decide +kernel)
