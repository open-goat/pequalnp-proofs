import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135177_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135177_aux

theorem PEqualNP.Outside.L_meta_135177 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365756534662330231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135177_aux.witness (by decide +kernel)
