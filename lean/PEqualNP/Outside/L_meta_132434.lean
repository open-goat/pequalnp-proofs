import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132434_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132434_aux

theorem PEqualNP.Outside.L_meta_132434 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444766017948068008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132434_aux.witness (by decide +kernel)
