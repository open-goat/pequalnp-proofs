import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133075
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133075

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133075 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18320359879387167551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133075.wit (by decide +kernel)
