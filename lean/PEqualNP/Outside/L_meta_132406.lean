import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132406
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [6, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132406

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132406 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11601271534700067488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132406.wit (by decide +kernel)
