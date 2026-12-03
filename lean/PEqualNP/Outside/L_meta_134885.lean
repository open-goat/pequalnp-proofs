import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134885_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134885_aux

theorem PEqualNP.Outside.L_meta_134885 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18134587958537945139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134885_aux.witness (by decide +kernel)
