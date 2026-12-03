import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133135_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.and, [15, 3]⟩,
    ⟨.or, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133135_aux

theorem PEqualNP.Outside.L_meta_133135 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24206027301907136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133135_aux.witness (by decide +kernel)
