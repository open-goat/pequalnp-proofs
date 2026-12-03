import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133116
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [12, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133116

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133116 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18190312054873704512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133116.wit (by decide +kernel)
