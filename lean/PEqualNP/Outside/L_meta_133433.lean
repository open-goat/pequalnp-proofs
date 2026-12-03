import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133433_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [15, 11]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_133433_aux

theorem PEqualNP.Outside.L_meta_133433 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442052522875027215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133433_aux.witness (by decide +kernel)
