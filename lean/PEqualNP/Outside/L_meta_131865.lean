import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131865_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131865_aux

theorem PEqualNP.Outside.L_meta_131865 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444623390539542591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131865_aux.witness (by decide +kernel)
