import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135300_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_135300_aux

theorem PEqualNP.Outside.L_meta_135300 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17308271762507759651 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135300_aux.witness (by decide +kernel)
