import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135586_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135586_aux

theorem PEqualNP.Outside.L_meta_135586 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1232598302363197600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135586_aux.witness (by decide +kernel)
