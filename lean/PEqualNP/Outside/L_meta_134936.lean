import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134936_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134936_aux

theorem PEqualNP.Outside.L_meta_134936 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14621741014699397120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134936_aux.witness (by decide +kernel)
