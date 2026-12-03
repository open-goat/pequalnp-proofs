import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131456
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [1, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [10, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131456

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131456 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506114311175485183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131456.wit (by decide +kernel)
