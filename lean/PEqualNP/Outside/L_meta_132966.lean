import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132966_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.or, [15, 13]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132966_aux

theorem PEqualNP.Outside.L_meta_132966 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1925914154027856048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132966_aux.witness (by decide +kernel)
