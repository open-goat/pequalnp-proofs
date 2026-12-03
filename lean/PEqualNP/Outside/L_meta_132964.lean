import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132964
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [9]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132964

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132964 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433962803600814031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132964.wit (by decide +kernel)
