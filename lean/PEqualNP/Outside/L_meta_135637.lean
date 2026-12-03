import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135637_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [11, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135637_aux

theorem PEqualNP.Outside.L_meta_135637 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12315834138077725125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135637_aux.witness (by decide +kernel)
