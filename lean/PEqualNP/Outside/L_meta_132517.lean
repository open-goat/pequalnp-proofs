import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132517
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132517

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132517 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67084498364202666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132517.wit (by decide +kernel)
