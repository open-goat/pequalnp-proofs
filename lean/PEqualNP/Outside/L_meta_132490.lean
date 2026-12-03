import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132490
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [10, 12]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132490

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132490 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940648722635025653 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132490.wit (by decide +kernel)
