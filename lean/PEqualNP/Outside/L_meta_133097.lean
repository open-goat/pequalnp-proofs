import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133097_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [17, 11]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133097_aux

theorem PEqualNP.Outside.L_meta_133097 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16104976804841788160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133097_aux.witness (by decide +kernel)
