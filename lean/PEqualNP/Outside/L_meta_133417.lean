import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133417_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133417_aux

theorem PEqualNP.Outside.L_meta_133417 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376772443407669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133417_aux.witness (by decide +kernel)
