import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132440
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132440

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132440 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (379428543572278508 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132440.wit (by decide +kernel)
