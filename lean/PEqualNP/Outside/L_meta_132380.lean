import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132380
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132380

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2373362846621748428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132380.wit (by decide +kernel)
