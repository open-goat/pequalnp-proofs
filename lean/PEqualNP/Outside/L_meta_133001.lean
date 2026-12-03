import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133001
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133001

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133001 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4551730889536618496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133001.wit (by decide +kernel)
