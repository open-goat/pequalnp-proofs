import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133075_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [2, 15]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133075_aux

theorem PEqualNP.Outside.L_meta_133075 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18320359879387167551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133075_aux.witness (by decide +kernel)
