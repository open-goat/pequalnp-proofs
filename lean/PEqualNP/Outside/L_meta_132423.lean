import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132423
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [0, 11]⟩, ⟨.not, [10]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132423

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132423 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11719107997089988604 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132423.wit (by decide +kernel)
