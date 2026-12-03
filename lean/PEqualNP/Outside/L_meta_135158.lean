import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135158_aux

theorem PEqualNP.Outside.L_meta_135158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (284386427648802546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135158_aux.witness (by decide +kernel)
