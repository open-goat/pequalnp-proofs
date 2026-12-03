import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132402
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [1, 12]⟩, ⟨.not, [9]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132402

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132402 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17212945417776529418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132402.wit (by decide +kernel)
