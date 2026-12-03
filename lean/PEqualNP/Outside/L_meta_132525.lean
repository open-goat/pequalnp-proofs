import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132525
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132525

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132525 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506092379858971340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132525.wit (by decide +kernel)
