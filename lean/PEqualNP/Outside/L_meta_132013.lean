import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132013
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132013

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132013 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15923843151161219594 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132013.wit (by decide +kernel)
