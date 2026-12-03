import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132016
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132016

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5066270308847037088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132016.wit (by decide +kernel)
