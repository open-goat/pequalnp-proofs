import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132438
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132438

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132438 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14846959131152080213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132438.wit (by decide +kernel)
