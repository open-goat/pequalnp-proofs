import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134915_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134915_aux

theorem PEqualNP.Outside.L_meta_134915 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723426012140675308 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134915_aux.witness (by decide +kernel)
