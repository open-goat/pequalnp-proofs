import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133066
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [10]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133066

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12460519710899603897 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133066.wit (by decide +kernel)
