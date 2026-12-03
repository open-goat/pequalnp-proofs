import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132383
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132383

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132383 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17318406925985186306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132383.wit (by decide +kernel)
