import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133046
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133046

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133046 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14745243271761559569 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133046.wit (by decide +kernel)
