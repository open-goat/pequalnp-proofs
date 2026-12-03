import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133020_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133020_aux

theorem PEqualNP.Outside.L_meta_133020 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12440353969244819541 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133020_aux.witness (by decide +kernel)
