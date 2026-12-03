import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135111_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135111_aux

theorem PEqualNP.Outside.L_meta_135111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17332244488890373631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135111_aux.witness (by decide +kernel)
