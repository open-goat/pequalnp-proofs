import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134567_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134567_aux

theorem PEqualNP.Outside.L_meta_134567 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4639533273194884768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134567_aux.witness (by decide +kernel)
