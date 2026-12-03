import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135335_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135335_aux

theorem PEqualNP.Outside.L_meta_135335 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829767442183875077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135335_aux.witness (by decide +kernel)
