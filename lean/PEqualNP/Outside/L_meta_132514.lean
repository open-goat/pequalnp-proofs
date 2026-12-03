import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132514
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132514

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132514 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10011688888821857075 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132514.wit (by decide +kernel)
