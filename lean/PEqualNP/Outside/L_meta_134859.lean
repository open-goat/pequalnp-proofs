import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134859_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134859_aux

theorem PEqualNP.Outside.L_meta_134859 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428767612441666447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134859_aux.witness (by decide +kernel)
