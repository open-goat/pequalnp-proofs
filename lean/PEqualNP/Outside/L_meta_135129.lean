import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135129_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135129_aux

theorem PEqualNP.Outside.L_meta_135129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766740258259207943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135129_aux.witness (by decide +kernel)
