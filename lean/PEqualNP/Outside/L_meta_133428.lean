import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133428_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133428_aux

theorem PEqualNP.Outside.L_meta_133428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17798263112761026319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133428_aux.witness (by decide +kernel)
