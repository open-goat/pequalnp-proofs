import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133083
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133083

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133083 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (796010181331779464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133083.wit (by decide +kernel)
