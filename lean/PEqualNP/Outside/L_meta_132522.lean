import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132522_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132522_aux

theorem PEqualNP.Outside.L_meta_132522 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3692801581026115328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132522_aux.witness (by decide +kernel)
