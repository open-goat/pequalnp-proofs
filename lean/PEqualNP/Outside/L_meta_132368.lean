import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132368
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132368

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132368 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397485887762648266 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132368.wit (by decide +kernel)
