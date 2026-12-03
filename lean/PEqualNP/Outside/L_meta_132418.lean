import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132418
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132418

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2016235748619590400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132418.wit (by decide +kernel)
