import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134802
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [10, 14]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134802

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (580331327587156036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134802.wit (by decide +kernel)
