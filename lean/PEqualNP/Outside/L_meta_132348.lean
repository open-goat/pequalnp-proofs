import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132348
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132348

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132348 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12259642578276743024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132348.wit (by decide +kernel)
