import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131985
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [3, 10]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131985

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17360515424010960892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131985.wit (by decide +kernel)
