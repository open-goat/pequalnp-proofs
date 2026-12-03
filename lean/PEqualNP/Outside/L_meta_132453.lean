import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132453_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132453_aux

theorem PEqualNP.Outside.L_meta_132453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835181203814576247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132453_aux.witness (by decide +kernel)
