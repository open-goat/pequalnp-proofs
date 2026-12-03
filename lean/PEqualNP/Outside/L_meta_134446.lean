import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134446_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [10, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134446_aux

theorem PEqualNP.Outside.L_meta_134446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080581328010612752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134446_aux.witness (by decide +kernel)
