import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135337_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135337_aux

theorem PEqualNP.Outside.L_meta_135337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578669524550154955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135337_aux.witness (by decide +kernel)
