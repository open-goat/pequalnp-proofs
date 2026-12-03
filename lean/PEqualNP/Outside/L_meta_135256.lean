import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135256_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.or, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135256_aux

theorem PEqualNP.Outside.L_meta_135256 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441395828677085195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135256_aux.witness (by decide +kernel)
