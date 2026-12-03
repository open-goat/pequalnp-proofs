import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132466
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132466

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132466 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700743158569535626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132466.wit (by decide +kernel)
