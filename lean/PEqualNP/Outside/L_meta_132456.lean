import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132456_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [12, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132456_aux

theorem PEqualNP.Outside.L_meta_132456 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4105304805401471144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132456_aux.witness (by decide +kernel)
