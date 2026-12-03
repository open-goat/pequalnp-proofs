import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132410
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132410

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16933309420935356576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132410.wit (by decide +kernel)
