import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135166_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135166_aux

theorem PEqualNP.Outside.L_meta_135166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3683965386228784904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135166_aux.witness (by decide +kernel)
