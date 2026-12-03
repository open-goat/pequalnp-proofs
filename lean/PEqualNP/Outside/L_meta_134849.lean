import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134849_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [10, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134849_aux

theorem PEqualNP.Outside.L_meta_134849 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223209310950812672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134849_aux.witness (by decide +kernel)
