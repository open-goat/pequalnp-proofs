import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135213_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135213_aux

theorem PEqualNP.Outside.L_meta_135213 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149477360585407536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135213_aux.witness (by decide +kernel)
