import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133129_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.and, [16, 1]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133129_aux

theorem PEqualNP.Outside.L_meta_133129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446613201760063484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133129_aux.witness (by decide +kernel)
