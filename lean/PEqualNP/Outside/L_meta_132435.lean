import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132435_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132435_aux

theorem PEqualNP.Outside.L_meta_132435 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4334780784918456552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132435_aux.witness (by decide +kernel)
