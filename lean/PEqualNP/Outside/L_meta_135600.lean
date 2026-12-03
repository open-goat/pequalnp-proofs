import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135600_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135600_aux

theorem PEqualNP.Outside.L_meta_135600 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (418048546701063408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135600_aux.witness (by decide +kernel)
