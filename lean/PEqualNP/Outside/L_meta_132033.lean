import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132033
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132033

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9857527190085693632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132033.wit (by decide +kernel)
