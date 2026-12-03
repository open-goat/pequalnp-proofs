import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134534_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134534_aux

theorem PEqualNP.Outside.L_meta_134534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149687373546063109 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134534_aux.witness (by decide +kernel)
