import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132382
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132382

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132382 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17931627639220535381 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132382.wit (by decide +kernel)
