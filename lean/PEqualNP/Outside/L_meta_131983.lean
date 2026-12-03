import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131983
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131983

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131983 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17203834418322505584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131983.wit (by decide +kernel)
