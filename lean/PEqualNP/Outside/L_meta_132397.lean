import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132397
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132397

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909821375970738227 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132397.wit (by decide +kernel)
