import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132403_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132403_aux

theorem PEqualNP.Outside.L_meta_132403 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48606849264017160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132403_aux.witness (by decide +kernel)
