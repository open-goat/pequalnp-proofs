import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132015
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132015

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132015 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8391460048551575296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132015.wit (by decide +kernel)
