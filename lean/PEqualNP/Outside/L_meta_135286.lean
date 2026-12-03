import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135286_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135286_aux

theorem PEqualNP.Outside.L_meta_135286 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (960691686764232896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135286_aux.witness (by decide +kernel)
