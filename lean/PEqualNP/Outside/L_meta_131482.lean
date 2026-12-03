import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131482
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131482

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131482 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915567495140650767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131482.wit (by decide +kernel)
